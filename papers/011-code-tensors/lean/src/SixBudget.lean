import RestrictedLeaves
import EachBudget
noncomputable section
namespace Candidate.Mask
open Finset
open scoped ComplexConjugate
variable {X Y Q : Type} [Fintype X] [Fintype Y] [Fintype Q] [DecidableEq Q] {n j : ℕ}

variable (p : Law)

theorem row_six (M : Block X Y Q n) (hn : n ≤ j)
    (hu : energy M = 1) (control : SixSlices p n M (1 / Fintype.card Q))
    (P : sample Q n → Reject (X × Y)) (D : sample Q n → X × X → ℂ)
    (action : ∀ h, (P h).cut = onLetters (D h))
    {R : ℝ} (hR : 0 ≤ R) (size : ∀ h, mass (D h) ≤ R) :
    mass ((Reject.history P).cut (historyState p M)) ^ 2 ≤ R * (6^j / Fintype.card Q) := by
  have hw (ω : sample Q n) : Real.sqrt (sampleProb p ω)^2 = sampleProb p ω :=
    Real.sq_sqrt (sampleProb_nn p ω)
  refine history_budget P D (current p M) (fun ω => Real.sqrt (sampleProb p ω)) ?_
    action hR size ?_
  · simp only [hw]; exact batch_unit p _
  · have H : momentCost p M ≤ 6^j / Fintype.card Q := by
      apply (six_estimate p n M _ control).trans
      rw [hu,mul_one,← mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) (by positivity)
    simp only [momentCost,trace_energy,Complex.ofReal_re] at H
    simp only [hw]
    exact H

end Candidate.Mask
