import ScaleTime
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16000
variable {α : Type} {Γ : Ctx α}
variable {β : Type} {Δ : Ctx β} {g : β → α}
 {I J K L : α → Type} [∀ x, Radix (I x)] [∀ x, Radix (J x)] [∀ x, Radix (K x)] [∀ x, Radix (L x)]
 {n m : α → ℕ}
open Astra.Build

variable {X : α → Type} {f : ∀ x,X x → Build.BitVec (I x)}
 {b : ∀ x,X x → Build.BitVec (J x)} {c : ∀ x,X x → Build.BitVec (K x)}
 {v : ∀ x,Block (f x) (b x) (n x)}

lemma fitCard [∀ x,Fintype (I x)] (d : Fit Γ I) :
    FinT Γ (fun x => Fintype.card (I x)) :=
  Fit.fin d.card (d.bd.mono fun _ => (rsize _).symm.le)
lemma workFit (t : FinT Γ n) : FinT Γ (fun x => Cert.work (n x)) :=
  (scaleFit t t).plus (addFit t)
lemma sumFit (t : FinT Γ n) (s : FinT Γ m) :
    FinT Γ (fun x => n x + m x * Cert.work (n x)) := t.plus (s.times (workFit t))
def Coeff (Γ : Ctx α) {J : α → Type} [∀ x, Radix (J x)] (z : ∀ x,J x → ℤ) :=
  ∀ ⦃β : Type⦄ ⦃Δ : Ctx β⦄ ⦃g : β → α⦄, Ext Γ Δ g → ∀ i : ∀ y, J (g y),
    KeyT Δ i → Signed Δ (fun y => z (g y) (i y))
def Port (Γ : Ctx α) {J I : α → Type} [∀ x, Radix (J x)] [∀ x, Radix (I x)]
    {n : α → ℕ} (p : ∀ x,J x → Fin (n x) → I x) :=
  ∀ ⦃β : Type⦄ ⦃Δ : Ctx β⦄ ⦃g : β → α⦄, Ext Γ Δ g → ∀ i : ∀ y, J (g y),
    KeyT Δ i → MapT Δ (fun y => p (g y) (i y))

lemma sumCongr {Y A : Type} [Radix A] {n m k : ℕ} (f : Y → Build.BitVec A)
    (a : Fin m → Y → ℤ) (z : Fin m → ℤ) (p : Fin m → Fin n → A)
    (q : ∀ i y, f y ∘ p i = digits n (a i) y)
    (r s : Fin k → Fin m) (e : r = s) :
    snap (sumFin f n k (a ∘ r) (z ∘ r) (p ∘ r) (fun i => q (r i))) =
      snap (sumFin f n k (a ∘ s) (z ∘ s) (p ∘ s) (fun i => q (s i))) := by subst r; rfl

theorem sumTime (d : Fit Γ I) (t : FinT Γ n) (s : FinT Γ m)
    (a : ∀ x,Fin (m x) → X x → ℤ) {z : ∀ x,Fin (m x) → ℤ}
    {p : ∀ x,Fin (m x) → Fin (n x) → I x} (c : Coeff Γ z) (r : Port Γ p)
    (q : ∀ x i y, f x y ∘ p x i = digits (n x) (a x i) y) :
    Wired Γ (fun x => sumFin (f x) (n x) (m x) (a x) (z x) (p x) (q x)) := by
  let k := fun x j (h : j ≤ m x) (i : Fin j) => (⟨m x-j+i.val,by omega⟩ : Fin (m x))
  let v := fun x j h => sumFin (f x) (n x) j (a x ∘ k x j h) (z x ∘ k x j h)
    (p x ∘ k x j h) (fun i => q x (k x j h i))
  have u := climb s (fun x j h => snap (v x j h)) (by
    apply Wired.save _ d t (sumFit t (.fixed _))
    simp only [v,sumFin.eq_1]
    apply Wired.same
    exact (Wired.zero d t).weaken d t (sumFit t (.fixed _))) (by
    intro β Δ g e j h hj
    exact Wired.bound _ (d.extn e) (t.extn e) (sumFit (t.extn e) h)) (by
    intro β Δ g e j h hj old
    let l := fun y => k (g y) (j y+1) (hj y)
    let w := t.extn e
    let b := d.extn e
    let i := fun y => l y 0
    have hi : KeyT Δ i := ((e.fast s.val).sub (h.val.add (.num 1))).add (.num 0)
    let sn := scaleFit w w
    let sm := sumFit w h
    let zs := sumFit w (h.plus (.fixed (Fin 1)))
    apply Wired.save _ b w zs
    simp only [v,sumFin.eq_2]
    apply Wired.same
    apply Wired.weaken _ b ((sn.plus sm).plus (addFit w)) zs
    apply Wired.togetherTime _ _ b w sn sm
    · exact (mulTime w (fun y => a (g y) (i y)) (c e i hi)).inputs (r e i hi) w b sn
    · apply Wired.load _ b w sm
      apply old.congr
      intro y
      apply sumCongr (f (g y)) (a (g y)) (z (g y)) (p (g y)) (q (g y))
        (k (g y) (j y) (hj y).le) (fun i => l y i.succ)
      funext i; apply Fin.ext; dsimp only [l,k,Fin.val_succ]
      have := hj y; omega)
  apply Wired.load _ d t (sumFit t s)
  apply u.congr
  intro x
  apply sumCongr (f x) (a x) (z x) (p x) (q x) (k x _ le_rfl) id
  funext i; apply Fin.ext; simp [k]

theorem weightedTime [∀ x,Fintype (J x)] (d : Fit Γ I) (t : FinT Γ n) (s : Fit Γ J)
    (a : ∀ x,J x → X x → ℤ) {z : ∀ x,J x → ℤ}
    {p : ∀ x,J x → Fin (n x) → I x} (c : Coeff Γ z) (r : Port Γ p)
    (q : ∀ x i y, f x y ∘ p x i = digits (n x) (a x i) y) :
    Wired Γ (fun x => weighted (f x) (n x) (a x) (z x) (p x) (q x)) := by
  unfold weighted
  apply Wired.same
  apply sumTime d t (fitCard s)
  · intro β Δ g e i h
    exact c e _ ((MapT.unenum (I:=J)) e i h)
  · intro β Δ g e i h
    exact r e _ ((MapT.unenum (I:=J)) e i h)

end
end PriceTime
