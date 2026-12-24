import Finite539
noncomputable section
namespace Candidate
open Finset
variable {x : ℝ} {j t d b q : ℕ}

theorem first_error (hx : 10 ≤ x) (hj : (j:ℝ) ≤ x) (ht : (12:ℝ)^j ≤ x)
    (hq : 0 < (q:ℝ)) (hb : (b:ℝ)*x^31 ≤ q) :
    (j * Real.sqrt (b * (12^j / (q:ℝ)))) * x^9 ≤ 1 := by
  have pos : 0 < x := by linarith
  have E : Real.sqrt (b * (12^j / (q:ℝ))) * x^10 ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow,Real.sq_sqrt (by positivity),← pow_mul,one_pow,← mul_div_assoc,
      div_mul_eq_mul_div,div_le_iff₀ hq,one_mul,mul_assoc]
    apply le_trans _ hb
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ x^(10*2))).trans
    rw [← pow_succ']
    exact pow_le_pow_right₀ (by linarith) (by decide)
  rw [mul_comm (j:ℝ),mul_assoc]
  apply le_trans _ E
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  rw [pow_succ' x 9]
  exact mul_le_mul_of_nonneg_right hj (by positivity)

theorem second_error (hx : 10 ≤ x) (hd : (d:ℝ)+1 ≤ x^11)
    (hj : (4:ℝ)^j ≤ x) (q : ℕ) (hq : 0 < q) :
    (((d:ℝ)+1)^2 * (4^j / (q:ℝ)^t) * ((x^32)⁻¹ * q^t)) * x^9 ≤ 1 := by
  have pos : 0 < x := by linarith
  have E : ((d:ℝ)+1)^2 * 4^j * x^9 ≤ x^32 := by
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ (by positivity) hd 2) hj (by positivity)
        (by positivity)) (by positivity)) _
    rw [← pow_mul,← pow_succ,← pow_add]
  calc
    _ = (((d:ℝ)+1)^2 * 4^j * x^9) / x^32 := by field_simp
    _ ≤ 1 := (div_le_one (by positivity)).mpr E

theorem third_error (hx : 10 ≤ x) (hd : x^10 ≤ (d:ℝ))
    (h : (2:ℝ)^(2*t)*2^j ≤ x) :
    ((2:ℝ)^(2*t)*2^j / d) * x^9 ≤ 1 := by
  have pos : 0 < x := by linarith
  have pd := lt_of_lt_of_le (pow_pos pos 10) hd
  rw [div_mul_eq_mul_div,div_le_iff₀ pd,one_mul]
  apply le_trans _ hd
  rw [pow_succ' x 9]
  exact mul_le_mul_of_nonneg_right h (by positivity)

end Candidate
