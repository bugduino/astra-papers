import MaskFrames
import IndexLimit

/-! A convenient common form of the explicit exceptional-mass estimates
in Sections 7.4 and 9. -/
noncomputable section
namespace Comparison.Lifting
open Depth Frag Real Filter
open scoped Classical
variable {x a m D q R B k : ℝ} {N t L : ℕ}

theorem avoidance (hq : 0 ≤ q) (hq' : q ≤ 1/2) (hl : 16*q*t ≤ L) :
    exp (-(L:ℝ)/8) ≤ (1-q)^t := by
  have ht : 0 < 1-q := by linarith
  have h : (1-q)⁻¹ ≤ 1+2*q := by
    rw [← one_div,div_le_iff₀ ht]; nlinarith
  have hg := log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [log_inv] at hg
  rw [← log_le_log_iff (exp_pos _) (pow_pos ht _),log_exp,log_pow]
  linarith [mul_le_mul_of_nonneg_right (show -2*q ≤ log (1-q) by linarith)
    (Nat.cast_nonneg (α:=ℝ) t)]

theorem row_error (hN : 2 ≤ N) (hq : 0 ≤ q) (hq' : q ≤ 1/2) (hl : 16*q*t ≤ L)
    (hr : 64*((rounds N:ℝ)+3) ≤ L) :
    (rounds N + 1 : ℝ)*tiny L + cut N (2*L) + cut N (13*L) < (1-q)^t / 10 := by
  have h1 := Matching.tiny_cut (j := 2*L) (i := L) hN (by omega)
  have h2 := Matching.tiny_cut (j := 13*L) (i := L) hN (by omega)
  have hi : 10*((rounds N:ℝ)+3)*tiny L < exp (-(L:ℝ)/8) := by
    rw [tiny,← div_eq_mul_inv,div_lt_iff₀ (by positivity),← exp_log (by norm_num : (0:ℝ) < 2),
      ← exp_nat_mul,← exp_add]
    apply lt_of_lt_of_le _ (add_one_le_exp _)
    linarith [mul_le_mul_of_nonneg_left log_two (Nat.cast_nonneg (α:=ℝ) L),
      Nat.cast_nonneg (α:=ℝ) (rounds N)]
  linarith [avoidance hq hq' hl]

theorem row_old (hr : 0 < R) (hb : 0 < B) (hbr : B < R) (k : ℝ) :
    Budget R B ((2:ℝ)^(-k)) ⌊k/(logb 2 (R/B))⌋₊ := by
  have hp := log_pos ((one_lt_div hb).mpr hbr)
  have hp' : 0 < log 2 := by linarith [log_two]
  have hi := Nat.lt_floor_add_one (k/(logb 2 (R/B)))
  rw [logb,div_lt_iff₀ (by positivity),← mul_div_assoc,lt_div_iff₀ hp'] at hi
  unfold Budget
  rw [← log_lt_log_iff one_pos (by positivity),log_mul (by positivity) (by positivity),
    log_one,log_pow,log_rpow (by norm_num),Nat.cast_add,Nat.cast_one]
  simp only [logb]
  linarith

theorem row_new (hm : 1 < m) (ha : 0 < a) (hn : (N:ℝ) ≤ m^D)
    (hN : 2 ≤ N) (L : ℕ) {A C : ℝ} (hc : 0 < C) (hA : 0 < A)
    (hh : C/A = m^a) :
    Budget C A (cut N (22*L)) ⌊22*D/a*L⌋₊ := by
  have hm0 : 0 < m := by linarith
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h1 := log_le_log hn0 hn
  rw [log_rpow hm0] at h1
  have h2 := Nat.lt_floor_add_one (22*D/a*L)
  rw [div_mul_eq_mul_div,div_lt_iff₀ ha] at h2
  unfold Budget
  rw [← log_lt_log_iff one_pos (mul_pos (cut_pos hN _) (by positivity)),log_one,
    log_mul (cut_pos hN _).ne' (by positivity),cut,log_inv,log_pow,log_pow,hh,log_rpow hm0]
  push_cast
  rw [div_mul_eq_mul_div]
  linarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) L),
    mul_lt_mul_of_pos_right h2 (log_pos hm)]
end Comparison.Lifting
