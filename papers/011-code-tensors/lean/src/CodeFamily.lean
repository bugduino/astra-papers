import Evaluation
import FieldIndex

/-! A concrete family with the parameters and field size of 173. -/
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {h : ℕ}

def additiveExample (hh : 0 < h) :
    HalfCode (Fin (2*Nat.sqrt h)) (Fin (2^(2*h))) (Nat.sqrt h) :=
  letI : Field (Fin (2^(2*h))) := alphabetField hh
  evaluationCode (nodesFor h) (Fintype.card_fin _)

theorem example_closed (hh : 0 < h) :
    ClosedUnder ((alphabetField hh).toRing.toAddCommGroup) (additiveExample hh) := by
  letI : Field (Fin (2^(2*h))) := alphabetField hh
  exact evaluation_closed (nodesFor h) (Fintype.card_fin _)

theorem example_card (hh : 0 < h) :
    (additiveExample hh).words.card = (2^(2*h))^(Nat.sqrt h) := by
  simpa only [Fintype.card_coe,Fintype.card_fin] using (additiveExample hh).word_count

/-- Full formulation for a fixed explicit family in 532. -/
def Goal532 : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ c : ℝ, 0 < c ∧ ∃ h₀ : ℕ, 4 ≤ h₀ ∧
    ∀ h : ℕ, h₀ ≤ h → ∀ hp : 0 < h,
    let d := 2 * Nat.sqrt h
    let q : ℕ := 2^(2*h)
    HalfComparison (additiveExample hp) ⌊(q : ℝ)^A⌋₊ ⌊(q : ℝ)^(c*d)⌋₊ c
      ((q : ℝ)^(-c / Real.sqrt (Real.log d)))

end Candidate
