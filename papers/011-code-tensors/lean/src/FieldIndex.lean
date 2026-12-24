import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.Equiv.TransferInstance

/-! Transfer the field operations along a bijection. The resulting addition on
the labels is the additive law of a binary extension field. -/
noncomputable section
namespace Candidate
open scoped Classical

def alphabetField {h : ℕ} (hpos : 0 < h) : Field (Fin (2^(2*h))) := by
  let K := GaloisField 2 (2*h)
  letI : Fintype K := Fintype.ofFinite _
  have E : Fintype.card K = 2^(2*h) := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 (2*h) (by omega)
  exact (Fintype.equivFinOfCardEq E).symm.field

def nodesFor (h : ℕ) : Fin (2*Nat.sqrt h) ↪ Fin (2^(2*h)) :=
  Fin.castLEEmb (by have := Nat.sqrt_le_self h; have := Nat.lt_two_pow_self (n := 2*h); omega)

end Candidate
