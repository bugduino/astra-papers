import SignedMoving
noncomputable section
namespace Candidate
open Filter

def width (t : ℕ) := Real.sqrt (Real.log (2*(t:ℝ)))
def scaleAt (h t : ℕ) (c : ℝ) :=
  (((2^(2*h) : ℕ) : ℝ)^(c / width t))

theorem width_large : ∀ᶠ t : ℕ in atTop, 1 ≤ width t := by
  have E := Real.tendsto_log_atTop.comp
    (Tendsto.const_mul_atTop (show (0:ℝ) < 2 by norm_num) tendsto_natCast_atTop_atTop)
  filter_upwards [E.eventually (eventually_ge_atTop 1)] with t ht
  exact Real.one_le_sqrt.mpr ht

theorem cube_small {c : ℝ} (hc : 0 < c) :
    ∀ᶠ h : ℕ in atTop,
      Real.log (2*(h:ℝ)+1)^3 ≤ (c * Real.log 2)^2 * (2*h) := by
  have E := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 3 one_ne_zero).comp
    (tendsto_atTop_add_const_right atTop (1:ℝ)
      (Tendsto.const_mul_atTop (show (0:ℝ) < 2 by norm_num) tendsto_natCast_atTop_atTop))
  have pos := Real.log_pos (by norm_num : (1:ℝ) < 2)
  filter_upwards [E.eventually (gt_mem_nhds (show 0 < (c * Real.log 2)^2 by positivity)),
    eventually_gt_atTop 0] with h hh h0
  simp only [Function.comp_apply,one_mul,add_neg_cancel_right] at hh
  exact (div_lt_iff₀ (by positivity : 0 < 2*(h:ℝ))).mp hh |>.le

theorem large_scale {c : ℝ} (hc : 0 < c) {t h : ℕ} (ht : 1 ≤ t) (hth : t ≤ Nat.sqrt h)
    (hw : 1 ≤ width t)
    (hs : Real.log (2*(h:ℝ)+1)^3 ≤ (c * Real.log 2)^2 * (2*h)) :
    (2*(h:ℝ)+1)^(Nat.sqrt h) ≤ scaleAt h t c := by
  have pos := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have sw : 0 < width t := zero_lt_one.trans_le hw
  have hpos : (0:ℝ) < t := by exact_mod_cast ht
  have hl : 0 ≤ Real.log (2*(t:ℝ)) := Real.log_nonneg (by
    have H : (1:ℝ) ≤ t := by exact_mod_cast ht
    linarith)
  have E : width t ^ 2 ≤ Real.log (2*(h:ℝ)+1) := by
    rw [width,Real.sq_sqrt hl]
    apply Real.log_le_log (by positivity)
    have T : (t:ℝ) ≤ h := by exact_mod_cast hth.trans (Nat.sqrt_le_self h)
    linarith
  have lpos := (sq_nonneg _).trans E
  have R : (Nat.sqrt h:ℝ)^2 ≤ 2*h := by
    have H : (Nat.sqrt h:ℝ) * Nat.sqrt h ≤ h := by exact_mod_cast Nat.sqrt_le h
    nlinarith
  unfold scaleAt
  push_cast
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow,Real.log_rpow (by positivity),Real.log_pow]
  push_cast
  rw [div_mul_eq_mul_div,le_div_iff₀ sw]
  apply le_of_sq_le_sq _ (by positivity)
  have H := mul_le_mul R E (sq_nonneg _) (by positivity)
  have G := mul_le_mul_of_nonneg_right H (sq_nonneg (Real.log (2*h+1)))
  have F := mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ 2*h)
  nlinarith only [G,F]
end Candidate
