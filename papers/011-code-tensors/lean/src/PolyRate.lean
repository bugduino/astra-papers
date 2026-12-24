import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
noncomputable section
namespace Candidate
open Filter

/-- Absorb any fixed constant and polynomial loss, with a threshold
that may depend on the complete fixed instance. -/
theorem remove_poly {x y C : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hC : 0 ≤ C) (k : ℕ)
    (bound : ∀ᶠ n : ℕ in atTop, x^n ≤ C * ((n:ℝ)+1)^k * y^n) : x ≤ y := by
  by_contra! h
  have hp := hy.trans_lt h
  have hr : 0 ≤ y/x := div_nonneg hy hx
  have hs : y/x < 1 := (div_lt_one hp).2 h
  have T := (tendsto_pow_const_mul_const_pow_of_lt_one k hr hs).const_mul (C*2^k)
  have L : (1:ℝ) ≤ C*2^k*0 := by
    apply ge_of_tendsto T
    filter_upwards [bound, eventually_ge_atTop 1] with n hn hn1
    have H : (n:ℝ)+1 ≤ 2*n := by
      have E : (1:ℝ) ≤ n := by exact_mod_cast hn1
      linarith
    have B := hn.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) H k) hC)
      (pow_nonneg hy n))
    rw [div_pow, ← mul_div_assoc, ← mul_div_assoc,le_div_iff₀ (pow_pos hp _),one_mul]
    rw [mul_pow] at B
    simpa only [mul_assoc] using B
  rw [mul_zero] at L
  exact (not_le_of_gt one_pos) L

end Candidate
