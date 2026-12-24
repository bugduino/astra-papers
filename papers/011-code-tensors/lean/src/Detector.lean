import Arrays
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection

/-! Common detector (finite-dimensional step in 533). The witness is real
whenever the array space is real, including for subspaces of real and
imaginary parts. It is chosen once for the entire supplied subspace. -/
noncomputable section
namespace Candidate
open scoped InnerProductSpace
open Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- Selection of one real detector from a bound on the full span. -/
theorem detector (x : E) (W : Submodule ℝ E) {η : ℝ} (hn : 0 ≤ η) (hη : η < 1)
    (hx : x ≠ 0)
    (hs : ∀ y ∈ W, ⟪x,y⟫_ℝ^2 ≤ η * ‖x‖^2 * ‖y‖^2) :
    ∃ u : E, ‖u‖ = 1 ∧ Real.sqrt ((1-η) * ‖x‖^2) ≤ ⟪x,u⟫_ℝ ∧
      (∀ y ∈ W, ⟪y,u⟫_ℝ = 0) ∧
      ∀ y : E, ∀ z ∈ W, |⟪y,u⟫_ℝ| ≤ ‖y-z‖ := by
  let p : E := W.orthogonalProjection x
  have hp : p ∈ W := (W.orthogonalProjection x).property
  have ho : ∀ y ∈ W, ⟪y,x-p⟫_ℝ = 0 :=
    (W.mem_orthogonal _).mp (sub_orthogonalProjection_mem_orthogonal x)
  have he : ⟪x,p⟫_ℝ = ‖p‖^2 := by
    have := ho p hp
    rw [inner_sub_right, real_inner_comm x p, real_inner_self_eq_norm_sq] at this
    linarith
  have hb : (1-η)*‖x‖^2 ≤ ‖x-p‖^2 := by
    rw [norm_sub_sq_real]
    have h := hs p hp
    rw [he] at h ⊢
    have hh : ‖p‖ ^ 2 ≤ η * ‖x‖^2 := by
      by_cases hz : p = 0
      · rw [hz,norm_zero,zero_pow (by decide : 2 ≠ 0)]
        exact mul_nonneg hn (sq_nonneg _)
      rw [sq (‖p‖^2)] at h
      exact le_of_mul_le_mul_right h (sq_pos_of_pos (norm_pos_iff.mpr hz))
    linarith
  have hr : 0 < ‖x-p‖ := by
    have h0 := mul_pos (sub_pos.mpr hη) (sq_pos_of_pos (norm_pos_iff.mpr hx))
    nlinarith [norm_nonneg (x-p)]
  let u := ‖x-p‖⁻¹ • (x-p)
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
      inv_mul_cancel₀ hr.ne']
  have huW : ∀ y ∈ W, ⟪y,u⟫_ℝ = 0 := by
    intro y hy
    dsimp [u]
    rw [inner_smul_right, ho y hy, mul_zero]
  refine ⟨u,hu,?_,huW,?_⟩
  · have hh : ⟪x,x-p⟫_ℝ = ‖x-p‖^2 := by
      have := real_inner_self_eq_norm_sq (x-p)
      rw [inner_sub_left, ho p hp, sub_zero] at this
      exact this
    dsimp [u]
    rw [inner_smul_right, hh, sq ‖x-p‖, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
    exact Real.sqrt_le_iff.mpr ⟨hr.le,hb⟩
  · intro y z hz
    have h := abs_real_inner_le_norm (y-z) u
    rw [inner_sub_left, huW z hz, sub_zero, hu, mul_one] at h
    exact h
end Candidate
