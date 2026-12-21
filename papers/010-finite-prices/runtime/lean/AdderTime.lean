import AdderStep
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

open Astra.Cert
def shifts {Y : Type} (a b : Y → ℤ) (c : Y → Bool) : ℕ → (Y → ℤ) × (Y → ℤ) × (Y → Bool)
  | 0 => (a,b,c)
  | n+1 =>
    let q := shifts a b c n
    (fun y => q.1 y/2,fun y => q.2.1 y/2,fun y => carry (oddBit (q.1 y)) (oddBit (q.2.1 y)) (q.2.2 y))
theorem adcTime (t : FinT Γ n) (a b : ∀ x,X x → ℤ) (c : ∀ x,X x → Bool) :
    Wired Γ (fun x => Build.adc (n x) (a x) (b x) (c x)) := by
  let u := fun x j => shifts (a x) (b x) (c x) (n x-j)
  let v := fun x j => Build.adc j (u x j).1 (u x j).2.1 (u x j).2.2
  have p := climb t (fun x j _ => snap (v x j)) (by
    apply Wired.save _ (.fixed _) (.fixed _) (.fixed _)
    unfold v
    simp only [Build.adc]
    apply Wired.same
    apply Wired.select
    intro β Δ g e i h
    exact (Fast.num 0).congr fun y => Fin.elim0 (i y)) (by
    intro β Δ g e j h hj
    exact Wired.bound _ (argFit h) h ((Fit.fixed (Fin 40)).times h)) (by
    intro β Δ g e j h hj old
    have d := h.plus (.fixed (Fin 1))
    apply Wired.save _ (argFit d) d ((Fit.fixed (Fin 40)).times d)
    apply adcStep h
    apply Wired.load _ (argFit h) h ((Fit.fixed (Fin 40)).times h)
    apply old.congr
    intro y
    have eq : n (g y)-j y = n (g y)-(j y+1)+1 := by have := hj y; omega
    dsimp only [v,u]
    rw [eq]; rfl)
  apply Wired.load _ (argFit t) t ((Fit.fixed (Fin 40)).times t)
  exact p.congr fun x => by dsimp only [v,u]; rw [Nat.sub_self]; rfl

theorem adderTime (t : FinT Γ n) (a b : ∀ x,X x → ℤ) :
    Wired Γ (fun x => Build.add (n x) (a x) (b x)) := by
  let r := t.sum t
  let q := r.sum (.fixed Unit)
  let l := (Fit.fixed (Γ:=Γ) (Fin 40)).times t
  unfold Build.add
  apply Wired.same
  apply Wired.next _ _ r q (.fixed _) l
  · exact (Wired.bitConst r (.num _)).keep r
  · apply Wired.inputs (adcTime t a b (fun _ _ => false)) _ (argFit t) q l
    exact MapT.join t (MapT.left.comp MapT.left)
      (MapT.join t (MapT.left.comp (MapT.right t)) (MapT.right r))

lemma addFit (t : FinT Γ n) : FinT Γ (fun x => 1+40*n x) :=
  (Fit.fixed (Fin 1)).plus ((Fit.fixed (Fin 40)).times t)
theorem addAtTime (d : Fit Γ I) (t : FinT Γ n) (a b : ∀ x,X x → ℤ)
    {u v : ∀ x,Fin (n x) → I x} (p : MapT Γ u) (q : MapT Γ v)
    {hu : ∀ x y, f x y ∘ u x = digits (n x) (a x) y}
    {hv : ∀ x y, f x y ∘ v x = digits (n x) (b x) y} :
    Wired Γ (fun x => Build.addAt (f x) (n x) (a x) (b x) (u x) (v x) (hu x) (hv x)) :=
  (adderTime t a b).inputs (MapT.join t p q) (t.sum t) d (addFit t)

lemma Wired.togetherTime {w : α → ℕ} {a b : ∀ x,X x → ℤ}
    {v : ∀ x, Build.Num (f x) (w x) (a x) (n x)} {u : ∀ x, Build.Num (f x) (w x) (b x) (m x)}
    (p : Wired Γ v) (q : Wired Γ u) (d : Fit Γ I) (t : FinT Γ w) (hn : FinT Γ n) (hm : FinT Γ m) :
    Wired Γ (fun x => Build.together (v x) (u x)) :=
  (p.join q d t hn hm).next (adderTime t a b) d (t.sum t) (hn.plus hm) (addFit t)

end
end PriceTime
