import ProductBound
noncomputable section
namespace Candidate
open Finset

theorem block_count_bound (h : ℕ) :
    Nat.log 2 (2^(2*h)) + 1 ≤ 2^(1+2*Nat.sqrt h) := by
  rw [Nat.log_pow (by decide : 1 < 2),pow_add,pow_one,mul_comm 2 (Nat.sqrt h),pow_mul]
  have E := Nat.lt_succ_sqrt' h
  have B := Nat.pow_le_pow_left (show (Nat.sqrt h).succ ≤ 2^(Nat.sqrt h)
    from Nat.lt_two_pow_self) 2
  omega

theorem selectCost_bound {t j r : ℕ} (hj : j+t=r) :
    selectCost (2*t) j ≤ 2^((3+2*r)*2) := by
  rw [selectCost,pow_mul (2:ℝ) (3+2*r) 2]
  apply pow_le_pow_left₀ (by positivity)
  rw [← pow_add,pow_add _ 3]
  have E := pow_le_pow_right₀ (a := (2:ℝ)) (by norm_num)
    (show 2*t+j ≤ 2*r by omega)
  have H := one_le_pow₀ (n := 2*r) (show (1:ℝ) ≤ 2 by norm_num)
  linarith

/-- A coarse uniform bound suffices because the minimum moving half-size
may depend on the fixed circuit exponent. -/
theorem productLoss_bound {h t j : ℕ} (hh : 1 ≤ h) (hj : j+t=Nat.sqrt h) :
    productLoss (2^(2*h)) (2*t) j ≤ (((2^(2*h) : ℕ) : ℝ)^9) := by
  let r := Nat.sqrt h
  have E : (Nat.log 2 (2^(2*h)) : ℝ) + 1 ≤ 2^(1+2*r) := by
    exact_mod_cast block_count_bound h
  unfold productLoss
  apply (mul_le_mul (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_left₀ (by positivity) E j) 2)
    (mul_le_mul_of_nonneg_left (selectCost_bound hj) (by positivity))
    (mul_nonneg (by positivity) (sq_nonneg _)) (by positivity)).trans
  push_cast
  rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul,← pow_mul,← pow_mul,← pow_mul,
      ← pow_add,← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  have hr : r*r ≤ h := Nat.sqrt_le h
  have hs : r ≤ h := Nat.sqrt_le_self h
  have h1 : j ≤ r := by unfold r; omega
  nlinarith [Nat.mul_le_mul_left r h1]
end Candidate
