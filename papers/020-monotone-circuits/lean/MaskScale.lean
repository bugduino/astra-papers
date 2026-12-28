import MaskCost

/-! A logarithmic overhead, uniformly for an arbitrary number of
cells between m and any fixed power of m. -/
noncomputable section
namespace Comparison.Lifting
open Depth Frag Real Filter
open scoped Classical
variable {α D ε a : ℝ}

theorem space_uniform (hD : 1 ≤ D) (hα : 0 < α) (he : 0 < ε) (he' : ε ≤ 1/16) :
    ∀ᶠ m : ℝ in atTop, ∀ N : ℕ, m ≤ N → (N:ℝ) ≤ m^D → Space N (m^α) ε := by
  let c := (D+4)*2^27
  have hc : 0 < c := by unfold c; linarith
  filter_upwards [(isLittleO_log_rpow_atTop hα).def (inv_pos.mpr hc),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1),eventually_ge_atTop 2,
    (tendsto_rpow_atTop hα).eventually (eventually_ge_atTop 32),
    (tendsto_rpow_atTop hα).eventually (eventually_ge_atTop (-log ε))]
    with m h hm hm' hx hl
  intro N hmn hn
  have hN : 2 ≤ N := by exact_mod_cast (show (2:ℝ) ≤ N by linarith)
  have hn0 : 0 < (N:ℝ) := by linarith
  have hm0 : 0 < m := by linarith
  rw [Real.norm_of_nonneg (by linarith : 0 ≤ log m),Real.norm_of_nonneg
    (by positivity : 0 ≤ m^α),← div_eq_inv_mul,le_div_iff₀ hc] at h
  have hh := log_le_log hn0 hn
  rw [log_rpow hm0] at hh
  have hb := rounds_logb (N:=N) (by omega)
  rw [logb,log_mul (by norm_num) hn0.ne',le_div_iff₀ (by linarith [log_two])] at hb
  have hi := log_le_log (by positivity : 0 < 2*((N:ℝ)+1))
    (show 2*((N:ℝ)+1) ≤ 4*N by linarith)
  rw [log_mul (by norm_num) hn0.ne'] at hi
  unfold c at h
  refine ⟨hN,hx,?_,?_,he,he',hl⟩
  · linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
      mul_le_mul_of_nonneg_left log_two (Nat.cast_nonneg (α:=ℝ) (rounds N)),
      mul_le_mul_of_nonneg_right hD (by linarith : 0 ≤ log m)]
  · linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4),
      mul_le_mul_of_nonneg_right hD (by linarith : 0 ≤ log m)]

theorem count_levels (ha : 0 < a) (hD : 1 ≤ D) :
    ∃ (K : ℕ) (ω : ℝ), 0 < K ∧ 0 < ω ∧ ω ≤ a/192 ∧
      0 < ω*K ∧ ω*K ≤ a/192 ∧ D ≤ a/192*(71*K) := by
  obtain ⟨K,hK⟩ := exists_nat_gt (D/(a/192))
  have hd : 0 < D := by linarith
  have hk : 0 < (K:ℝ) := lt_trans (by positivity) hK
  rw [div_lt_iff₀ (by positivity)] at hK
  have hk' : 0 < K := by exact_mod_cast hk
  have h1 : (1:ℝ) ≤ K := by exact_mod_cast hk'
  refine ⟨K,a/192/K,hk',by positivity,div_le_self (by positivity) h1,by positivity,
    (div_mul_cancel₀ _ hk.ne').le,?_⟩
  linarith

end Comparison.Lifting
