import Models
noncomputable section
namespace Candidate
open Finset

/-- The factor 3 is two copies for the projector and one for the original
list. The comparison allows an exponent αr at d = 2r. -/
theorem projection_budget {q t r : ℕ} (hq : 1 ≤ q) {c α : ℝ}
    (slack : 8*c ≤ α) (ht : (t : ℝ) ≤ c*(2*r)) :
    q^(2*t) * ⌊(q : ℝ)^(c*(2*r))⌋₊ ≤ ⌊(q : ℝ)^(α*r)⌋₊ := by
  have one : (1:ℝ) ≤ q := by exact_mod_cast hq
  have pos : (0:ℝ) < q := by linarith
  apply Nat.le_floor
  rw [Nat.cast_mul,Nat.cast_pow]
  apply (mul_le_mul_of_nonneg_left (Nat.floor_le (Real.rpow_nonneg pos.le (c*(2*r))))
     (pow_nonneg pos.le (2*t))).trans
  rw [← Real.rpow_natCast,← Real.rpow_add pos]
  apply Real.rpow_le_rpow_of_exponent_le one
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right slack (Nat.cast_nonneg (α := ℝ) r)]

theorem projection_exponent {q r : ℕ} (hq : 1 ≤ q) {c α : ℝ} (hc : 0 ≤ c)
    (slack : 8*c ≤ α) :
    (q : ℝ)^(-α*r) ≤ (q : ℝ)^((-2*c)*(2*r)) := by
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq)
  nlinarith [mul_le_mul_of_nonneg_right slack (Nat.cast_nonneg (α := ℝ) r)]

end Candidate
