import WeightTime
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

abbrev Wiring (A B : Type) (n : ℕ) :=
  (B → A ⊕ Fin n) × (Fin n × Fin 3 → Bool × (A ⊕ Fin n))
def imageOf {X A B : Type} {n : ℕ} {f : X → Build.BitVec A} {b : X → Build.BitVec B}
    (v : Block f b n) : Wiring A B n := (v.read,gates v)
variable {f' : ∀ x,K x → X x → Build.BitVec (I x)}
  {b' : ∀ x,K x → X x → Build.BitVec (J x)}
  {a : ∀ x,∀ i : K x,Block (f' x i) (b' x i) (n x)}
def images (a : ∀ x,∀ i : K x,Block (f' x i) (b' x i) (n x)) (x : α) :=
  Radix.key _ (fun j => imageOf (a x j))
theorem storeAll [∀ x,Fintype (J x)] [∀ x,Fintype (K x)]
    (d : Fit Γ I) (s : Fit Γ J) (t : Fit Γ K) (l : FinT Γ n)
    (q : ∀ ⦃β : Type⦄ ⦃Δ : Ctx β⦄ ⦃g : β → α⦄, Ext Γ Δ g → ∀ i : ∀ y, K (g y),
      KeyT Δ i → Wired Δ (fun y => a (g y) (i y))) :
    Fast Γ (images a) := by
  apply MapT.table (v:=fun x j => imageOf (a x j)) _ t (snapSize d s l)
  intro β Δ g e i h
  exact (q e i h).save (d.extn e) (s.extn e) (l.extn e)
theorem imageBound (a : ∀ x,∀ i : K x,Block (f' x i) (b' x i) (n x))
    (d : Fit Γ I) (s : Fit Γ J) (t : Fit Γ K) (l : FinT Γ n) :
    Small Γ (fun x => width (images a x)) := by
  apply (t.arr (J:=fun x => Wiring (I x) (J x) (n x)) (snapSize d s l)).bits.mono
  intro x; exact Nat.succ_le_succ (Nat.log_mono_right
    (Radix.code (fun j => imageOf (a x j))).isLt.le)
theorem loadOne (a : ∀ x,∀ i : K x,Block (f' x i) (b' x i) (n x))
    (d : Fit Γ I) (s : Fit Γ J) (t : Fit Γ K) (l : FinT Γ n)
    (p : Fast Γ (images a)) (e : Ext Γ Δ g) (i : ∀ y, K (g y)) (h : KeyT Δ i) :
    Wired Δ (fun y => a (g y) (i y)) := by
  apply Wired.load _ (d.extn e) (s.extn e) (l.extn e)
  exact (MapT.read (v:=fun x j => imageOf (a x j)) t (snapSize d s l) p) e i h

lemma Fit.vec (t : FinT Γ n) (J : Type) [Radix J] [Fintype J] {r : ℕ}
    (hj : Fintype.card J ≤ r) (s : Small Γ (fun x => r^(n x))) :
    Fit Γ (fun x => Fin (n x) → J) := by
  refine ⟨t.arr (J:=fun _ => J) (.num _),s.mono fun x => ?_⟩
  rw [arrSize,finSize,rsize]
  exact Nat.pow_le_pow_left hj _
lemma FinT.transform {r : ℕ} (t : FinT Γ n) (w : FinT Γ m)
    (s : Small Γ (fun x => r^(n x))) :
    FinT Γ (fun x => n x * r^(n x) * Cert.stepCost r (m x)) :=
  (t.times (Fit.fin ((Fast.num r).power t.val t.small) s)).times (sumFit w (.fixed _))
lemma scFix {z : ℤ} : Signed Γ (fun _ => z) :=
  ⟨_,_,.num z.toNat,.num (-z).toNat,fun _ => by dsimp only; omega⟩
lemma fixedSigned {U : Type} [Radix U] (z : U → ℤ) {a : α → U} (h : KeyT Γ a) :
    Signed Γ (fun x => z (a x)) := by
  let v (i : U) := (z i).toNat
  let w (i : U) := (-(z i)).toNat
  letI : Fintype U := Fintype.ofEquiv _ (@Radix.code U _).symm
  have aux (f : U → ℕ) : Fast Γ (fun x => f (a x)) := by
    let B := univ.sup f
    let j (i : U) : Fin (B+1) := ⟨f i,Nat.lt_succ_of_le (le_sup (mem_univ i))⟩
    exact fixedMap j (a:=a) h
  exact ⟨_,_,aux v,aux w,fun x => by dsimp [v,w]; omega⟩

end
end PriceTime
