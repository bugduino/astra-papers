import ScaleRate
import SignedMixed
import From539
noncomputable section
namespace Candidate
open Finset Filter
open scoped Classical

theorem goal539_of_signed (prior : SignedMixedMoving) : Goal539 := by
  intro A hA
  obtain ⟨β,hβ,low,t₀,h₀,H⟩ := prior (A+1) (by linarith)
  let c := β/32
  have hc : 0 < c := by unfold c; positivity
  have cb : 32*c = β := by unfold c; ring
  have cle : c ≤ β := by linarith
  obtain ⟨t₁,hw⟩ := eventually_atTop.mp width_large
  obtain ⟨h₁,hcube⟩ := eventually_atTop.mp (cube_small hc)
  refine ⟨c,hc,max (max t₀ t₁) 2,max (max h₀ h₁) 6,by omega,?_⟩
  intro h hh r q C t I ht hi
  have T : t ≤ Nat.sqrt h := by unfold r at hi; omega
  have w := hw t (by omega)
  have size := large_scale hc (by omega : 1 ≤ t) T w (hcube h (by omega))
  let x := scaleAt h t c
  obtain ⟨hx,hj,h12,h2,hl⟩ := scale_estimates (by omega : 6 ≤ h) hi size
  have one : (1:ℝ) ≤ q := by
    exact_mod_cast one_le_pow₀ (n := 2*h) (by decide : (1:ℕ) ≤ 2)
  have qpos := zero_lt_one.trans_le one
  have xp : 0 < x := by unfold x; linarith
  have hB := split_count_scale (b := ⌊(q:ℝ)^c⌋₊) hc (by linarith) w (h := h) le_rfl
  obtain ⟨d,hd,E⟩ := mixed_slack hx hj h12 h2 hl (by unfold q; positivity : 0 < q) hB
  have a : (x^32)⁻¹ = (q:ℝ)^(-β / width t) := by
    have H := scale_power h t c 32
    push_cast at H
    rw [neg_mul,cb] at H
    unfold q; push_cast
    exact H
  have e : (x^2)⁻¹ = (q:ℝ)^((-2*c) / Real.sqrt (Real.log (2*t))) := by
    have G := scale_power h t c 2
    push_cast at G
    unfold q; push_cast
    exact G
  have hv : 0 ≤ (x^32)⁻¹ * (q:ℝ)^t := by positivity
  apply C.finite539 (by omega : 1 ≤ t) hi hd hv
  · intro L fi de sz y hy
    rw [a]
    have pos := mul_nonneg (show 0 ≤ (q:ℝ)^(-β / width t) * (q:ℝ)^t by positivity) (mass_nn y)
    apply signed_to_partial (h := h) (by omega) T sz y pos
    apply H h (by omega) t (by omega) T L sz y
    apply enlarge_joined _ _ _ hy
    · exact stationary_budget (by unfold r at hi; omega) le_rfl
    · exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le one
        (mul_le_mul_of_nonneg_right cle (Nat.cast_nonneg _)))
    · exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le one cle)
  · rw [Fintype.card_fin,← e]
    exact E
  · rw [Fintype.card_fin,← e]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact one_div_le_one_div_of_le (pow_pos xp 2)
      (pow_le_pow_right₀ (show 1 ≤ x by unfold x; linarith) (by decide : 2 ≤ 32)) |>
        (fun h => by simpa only [one_div] using h)

theorem goal540Poly_of_signed (prior : SignedMixedMoving) : Goal540Poly :=
  from539 (goal539_of_signed prior)
end Candidate
