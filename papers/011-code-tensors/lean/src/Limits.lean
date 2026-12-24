import Normalize

/-! Continuity of the entire comparison. No compactness or size bound
on representations of the summands is needed. -/
noncomputable section
namespace Candidate
open Finset
open scoped Classical ComplexConjugate
variable {U : Type} [Fintype U]
theorem mass_continuous : Continuous (mass (I := U)) := by
  exact continuous_finset_sum _ (fun i _ => (continuous_apply i).norm.pow _)

theorem overlap_continuous (v : U → ℂ) : Continuous (overlap v) :=
  continuous_finset_sum _ (fun i _ => continuous_const.mul (continuous_apply i).norm)

theorem cross_continuous (v : U → ℂ) : Continuous (cross v) :=
  continuous_finset_sum _ (fun i _ => continuous_const.mul (continuous_apply i))

theorem overlap_closure (v : U → ℂ) (D : Set (U → ℂ)) (ε : ℝ)
    (bound : ∀ x ∈ D, overlap v x ^ 2 ≤ ε * mass v * mass x) :
    ∀ x ∈ closure D, overlap v x ^ 2 ≤ ε * mass v * mass x := by
  have H := isClosed_le ((overlap_continuous v).pow 2)
    ((continuous_const (y := ε * mass v)).mul mass_continuous)
  exact fun _ hx => closure_minimal (fun x hx => bound x hx) H hx

theorem cross_closure (v : U → ℂ) (D : Set (U → ℂ)) (ε : ℝ)
    (bound : ∀ x ∈ D, ‖cross v x‖ ^ 2 ≤ ε * mass v * mass x) :
    ∀ x ∈ closure D, ‖cross v x‖ ^ 2 ≤ ε * mass v * mass x := by
  have H := isClosed_le ((cross_continuous v).norm.pow 2)
    ((continuous_const (y := ε * mass v)).mul mass_continuous)
  exact fun _ hx => closure_minimal (fun x hx => bound x hx) H hx

end Candidate
