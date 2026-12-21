import BankDims
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16000
variable {α : Type} {Γ : Ctx α} {i o l B : α → ℕ}
open Astra.Cert Astra.Finite.Packed

lemma packOrder {i : ℕ} (h : 2^100 ≤ i) : Placed (Packed.packingBy h) := by
  unfold Packed.packingBy
  apply placedOrder
lemma SatDim.trits (v : SatDim Γ i) :
    Domain Γ (fun x => Ternary.Address (2*Bank.j (i x))) := by
  have eq (x) : Radix.size (Ternary.Address (2*Bank.j (i x))) = 3^(2*Bank.j (i x)) :=
    (arrSize _ _).trans rfl
  refine ⟨((Fast.num 3).power v.mask.length v.mask.bound).congr (fun _ => (eq _).symm),
    (v.span.pow 2).mono ?_,by intro x; rw [eq]; exact pow_pos (by decide) _⟩
  intro x; rw [eq]
  refine (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) (2*Bank.j (i x))).trans ?_
  rw [←pow_mul,←pow_mul,mul_comm 2 (2*Bank.j (i x))]

lemma SatDim.halves (v : SatDim Γ i) {x : ∀ y, X (i y)}
    (u : Fast Γ (fun y => Radix.key _ (x y))) :
    Fast Γ (fun y => Radix.key _ (x y).1) ∧ Fast Γ (fun y => Radix.key _ (x y).2) := by
  have da := v.b.prod v.trits
  apply Fast.parts (v:=x) u
  simp only [arrSize,finSize]
  exact (v.t.length.pow 100).power da.length da.bound

attribute [local irreducible] Packed.U Packed.F Packed.A Packed.Q Packed.L Packed.K Packed.M Packed.D Bank.j Astra.Finite.orderedLines
theorem tapTime (v : SatDim Γ i) (j : ∀ y, Fin (Q (i y)))
    (f : Fast Γ (fun y => (j y).val)) (r : ∀ y, Addresses (K (i y)) (F (i y)) (A (i y)))
    (u : Fast Γ (fun y => Radix.key _ (r y))) :
    Fast Γ (fun y => Radix.key _ (Ternary.tap (Packed.packingBy (v.big y)) (j y) (r y))) := by
  have z := Fast.parts (v:=r) u (v.b.length.mul v.a.length)
  have w := Fast.parts (v:=fun y => (r y).2) z.2 v.a.length
  have key := slotTime (fun y => Packed.packingBy (v.big y)) (fun _ => packOrder _) j f
    v.mask v.span v.j (fun y => (r y).1) (fun y => (r y).2.2) z.1 w.2
  exact combine (a:=fun y => (r y).2.1)
    (b:=fun y => (Packed.packingBy (v.big y)).slot (j y) ((r y).1,(r y).2.2))
    w.1 key v.trits.length
#print axioms tapTime

end
end PriceTime
