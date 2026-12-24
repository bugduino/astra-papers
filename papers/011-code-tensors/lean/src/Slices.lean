import TraceAverage
noncomputable section
namespace Candidate.Mask
open Finset
open scoped ComplexConjugate

/-- All flattenings obtained by placing each of the n indices on
either side or pinning it to a fixed letter. Each pin earns θ in
the allowed rate. At the leaves the only requirement is deterministic.
There is no expectation hypothesis. -/
def Slices {Q : Type} [Fintype Q] (p : Law) : (n : ℕ) →
    {X Y : Type} → [Fintype X] → [Fintype Y] → Block X Y Q n → ℝ → Prop
  | 0, _, _, _, _, M, B =>
    (traceSq (fun i j => M i j default)).re ≤ B * energy M
  | n+1, _, _, _, _, M, B =>
    Slices p n (leftMove M) B ∧ Slices p n (rightMove M) B ∧
      ∀ a, Slices p n (slice M a) (p.θ * B)

variable {Q : Type} [Fintype Q] [DecidableEq Q] (p : Law)

theorem slice_estimate (n : ℕ) {X Y : Type} [Fintype X] [Fintype Y]
    (M : Block X Y Q n) (B : ℝ) (control : Slices p n M B) :
    momentCost p M ≤ 3^n * B * energy M := by
  induction n generalizing X Y B with
  | zero =>
    rw [Slices] at control
    simpa [momentCost,sampleProb,contract,batch] using control
  | succ n ih =>
    rw [Slices] at control
    obtain ⟨hl,hr,hpin⟩ := control
    have H₁ := ih (leftMove M) B hl
    have H₂ := ih (rightMove M) B hr
    rw [(energy_moves M).1] at H₁
    rw [(energy_moves M).2] at H₂
    have H₃ := sum_le_sum (s := univ) (fun a _ => ih _ _ (hpin a))
    rw [← mul_sum,energy_slices] at H₃
    let s := ∑ a, momentCost p (slice M a)
    have hs : 0 ≤ s := sum_nonneg fun _ _ => momentCost_nonneg _ _
    have E : (p.θ⁻¹-2)*s ≤ 3^n * B * energy M := by
      have pos := p.pos
      calc
        _ ≤ p.θ⁻¹ * s := mul_le_mul_of_nonneg_right (by linarith) hs
        _ ≤ p.θ⁻¹ * (3^n * (p.θ * B) * energy M) :=
          mul_le_mul_of_nonneg_left H₃ (by positivity)
        _ = _ := by field_simp; ring
    rw [cost_recurrence,pow_succ]
    unfold s at E
    linarith

end Candidate.Mask
