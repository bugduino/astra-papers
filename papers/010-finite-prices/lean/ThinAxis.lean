import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.LinearAlgebra.Matrix.SchurComplement

namespace Astra.Isotropy
noncomputable section
open Classical Finset Real
open scoped RealInnerProductSpace
variable {E J : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype J] [DecidableEq J]

lemma rank_det (b : Basis J ℝ E) (x : E) (f : E →ₗ[ℝ] ℝ) :
    LinearMap.det (LinearMap.id + f.smulRight x) = 1 + f x := by
  let c := fun j => b.repr x j
  let r := fun j => f (b j)
  have he : LinearMap.toMatrix b b (f.smulRight x) =
      Matrix.replicateCol Unit c * Matrix.replicateRow Unit r := by
    ext i j
    simp [LinearMap.toMatrix_apply,LinearMap.smulRight_apply,Matrix.mul_apply,c,r,mul_comm]
  rw [← LinearMap.det_toMatrix b,map_add,he,LinearMap.toMatrix_id,
    Matrix.det_one_add_replicateCol_mul_replicateRow]
  have h := congrArg f (b.sum_repr x)
  simp only [map_sum,map_smul,smul_eq_mul] at h
  simp only [dotProduct,c,r,mul_comm]
  rw [← h]; simp only [mul_comm]

def axis (v : E) : E →ₗ[ℝ] E :=
  LinearMap.id + (innerₛₗ ℝ v).smulRight ((-1/2:ℝ) • v)

lemma axis_det (b : Basis J ℝ E) (v : E) (hv : ‖v‖ = 1) :
    LinearMap.det (axis v) = 1/2 := by
  unfold axis
  rw [rank_det b]
  simp [real_inner_smul_right,real_inner_self_eq_norm_sq,hv]
  norm_num

lemma axis_norm (v x : E) (hv : ‖v‖ = 1) :
    ‖axis v x‖^2 = ‖x‖^2 - 3/4*⟪v,x⟫^2 := by
  simp only [axis,LinearMap.add_apply,LinearMap.id_apply,LinearMap.smulRight_apply,
    show (innerₛₗ ℝ v) x = ⟪v,x⟫ from rfl,← real_inner_self_eq_norm_sq]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  simp only [real_inner_self_eq_norm_sq,hv,real_inner_comm x v]
  ring

def unit (x : E) := ‖x‖⁻¹ • x

lemma smaller (v x : E) (hv : ‖v‖ = 1) (hx : x ≠ 0) :
    log ‖axis v x‖ ≤ log ‖x‖ - 3/8*⟪v,unit x⟫^2 := by
  have hp := norm_pos_iff.mpr hx
  have pos : 0 < ‖axis v x‖ := by
    have h := abs_real_inner_le_norm v x
    rw [hv,one_mul] at h
    have t := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at t
    nlinarith [axis_norm v x hv,norm_nonneg (axis v x)]
  have he := log_le_sub_one_of_pos (show 0 < ‖axis v x‖^2 / ‖x‖^2 by positivity)
  rw [log_div (by positivity) (by positivity),log_pow,log_pow] at he
  have eq : ‖axis v x‖^2 / ‖x‖^2 = 1-3/4*⟪v,unit x⟫^2 := by
    rw [axis_norm v x hv,unit,real_inner_smul_right]
    field_simp
    ring
  rw [eq] at he
  push_cast at he
  linarith
end
end Astra.Isotropy
