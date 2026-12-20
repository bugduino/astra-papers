import ThinAxis
namespace Astra.Isotropy
noncomputable section
open Classical Finset Real
open scoped RealInnerProductSpace
variable {E J : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype J] [DecidableEq J]

lemma ax_inj (v : E) (hv : ‖v‖ = 1) : Function.Injective (axis v) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have ht := axis_norm v x hv
  rw [hx,norm_zero] at ht
  have h := abs_real_inner_le_norm v x
  rw [hv,one_mul] at h
  have t := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at t
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg x]

lemma det_bound (b : Basis J ℝ E) :
    ∃ c : ℝ, ∀ x : J → E, (∀ j, ‖x j‖ ≤ 1) → |b.det x| ≤ c := by
  have hc : Continuous (fun x : J → E => b.toMatrix x) := by
    refine continuous_matrix fun i j => ?_
    exact ((b.coord i).continuous_of_finiteDimensional).comp (continuous_apply _)
  obtain ⟨c,h⟩ := (isCompact_closedBall (0 : J → E) 1).bddAbove_image hc.matrix_det.abs.continuousOn
  refine ⟨c,fun x hx => h ?_⟩
  refine ⟨x,?_,rfl⟩
  simpa only [Metric.mem_closedBall,dist_zero_right] using (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr hx

def weight (b : Basis J ℝ E) (T : E →ₗ[ℝ] E) :=
    log |LinearMap.det T| - ∑ j, log ‖T (b j)‖

lemma det_nz {T : E →ₗ[ℝ] E} (h : Function.Injective T) :
    LinearMap.det T ≠ 0 :=
  (T.isUnit_det ((LinearMap.isUnit_iff_ker_eq_bot _).mpr
    (LinearMap.ker_eq_bot.mpr h))).ne_zero

lemma one_unit {x : E} (hx : x ≠ 0) : ‖unit x‖ = 1 := by
  simp [unit,norm_smul,norm_ne_zero_iff.mpr hx]

lemma cap (b : Basis J ℝ E) :
    ∃ c : ℝ, ∀ T : E →ₗ[ℝ] E, Function.Injective T → weight b T ≤ c := by
  obtain ⟨c,hc⟩ := det_bound b
  refine ⟨log c,fun T inj => ?_⟩
  have nz (j) : T (b j) ≠ 0 := (map_ne_zero_iff T inj).mpr (b.ne_zero j)
  let f := fun j => unit (T (b j))
  have he : b.det f = (∏ j, ‖T (b j)‖⁻¹) * LinearMap.det T := by
    have hh := b.det.toMultilinearMap.map_smul_univ (fun j => ‖T (b j)‖⁻¹) (T ∘ b)
    change b.det f = _ • b.det (T ∘ b) at hh
    simpa only [Basis.det_comp,Basis.det_self,mul_one,smul_eq_mul] using hh
  have hp (j) : 0 < ‖T (b j)‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (nz j))
  have hl := hc f fun j => (one_unit (nz j)).le
  have ph := prod_pos (s:=univ) (fun j _ => hp j)
  rw [he,abs_mul,abs_of_pos ph] at hl
  have hd := abs_pos.mpr (det_nz inj)
  have he' := log_le_log (mul_pos ph hd) hl
  rw [Real.log_mul ph.ne' hd.ne',Real.log_prod _ _ (fun j _ => (hp j).ne')] at he'
  simp only [log_inv,sum_neg_distrib] at he'
  unfold weight; linarith

lemma improve (b : Basis J ℝ E) {T : E →ₗ[ℝ] E} (hi : Function.Injective T)
    (v : E) (hv : ‖v‖ = 1) :
    weight b T - 1 + 3/8 * ∑ j, ⟪v,unit (T (b j))⟫^2 ≤
      weight b ((axis v).comp T) := by
  have he := sum_le_sum (s:=univ) (fun j _ =>
    smaller v (T (b j)) hv ((map_ne_zero_iff T hi).mpr (b.ne_zero j)))
  rw [sum_sub_distrib,← mul_sum] at he
  unfold weight
  rw [LinearMap.det_comp,axis_det b v hv,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2),
    Real.log_mul (by norm_num) (abs_pos.mpr (det_nz hi)).ne',one_div,log_inv]
  simp only [LinearMap.comp_apply]
  linarith only [he,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
end
end Astra.Isotropy
