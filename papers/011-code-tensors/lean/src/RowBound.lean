import Slices

noncomputable section
namespace Candidate.Mask
open Finset
open scoped ComplexConjugate
variable {X Y Q : Type} [Fintype X] [Fintype Y] [Fintype Q] [DecidableEq Q] {n j : ℕ}

variable (p : Law)
omit [DecidableEq Q] in
theorem sampleProb_nn (ω : sample Q n) : 0 ≤ sampleProb p ω :=
  prod_nonneg fun _ _ => prob_nn _ _

/-- 538 (4) from the deterministic family of slice inequalities. -/
theorem fourth_bound (M : Block X Y Q n) (hn : n ≤ j)
    (hu : energy M = 1) (control : Slices p n M (4^j / Fintype.card Q)) :
    momentCost p M ≤ 12^j / Fintype.card Q := by
  apply (slice_estimate p n M _ control).trans
  rw [hu,mul_one,← mul_div_assoc,show (12:ℝ) = 3*4 by norm_num,mul_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) (by positivity)

def current (M : Block X Y Q n) (ω : sample Q n) (a : X × Y) :=
  contract p M ω a.1 a.2

def historyState (M : Block X Y Q n) (a : sample Q n × (X × Y)) :=
  (Real.sqrt (sampleProb p a.1) : ℂ) • current p M a.1 a.2

theorem row_budget (M : Block X Y Q n) (hn : n ≤ j)
    (hu : energy M = 1) (control : Slices p n M (4^j / Fintype.card Q))
    (P : sample Q n → Reject (X × Y)) (D : sample Q n → X × X → ℂ)
    (action : ∀ h, (P h).cut = onLetters (D h))
    {R : ℝ} (hR : 0 ≤ R) (size : ∀ h, mass (D h) ≤ R) :
    mass ((Reject.history P).cut (historyState p M)) ^ 2 ≤ R * (12^j / Fintype.card Q) := by
  have hw (ω : sample Q n) : Real.sqrt (sampleProb p ω)^2 = sampleProb p ω :=
    Real.sq_sqrt (sampleProb_nn p ω)
  refine history_budget P D (current p M) (fun ω => Real.sqrt (sampleProb p ω)) ?_
    action hR size ?_
  · simp only [hw]; exact batch_unit p _
  · have H := fourth_bound p M hn hu control
    simp only [momentCost,trace_energy,Complex.ofReal_re] at H
    simp only [hw]
    exact H

end Candidate.Mask
