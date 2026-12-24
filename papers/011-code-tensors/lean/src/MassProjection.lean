import Detector
noncomputable section
namespace Candidate
open Submodule
open scoped Classical
variable {A : Type} [Fintype A]

theorem mass_projection (W : Submodule ℂ (A → ℂ)) :
    ∃ P : (A → ℂ) →ₗ[ℂ] (A → ℂ), (∀ y, P y ∈ W) ∧ (∀ y ∈ W, P y = y) ∧
        ∀ y, mass (P y) ≤ mass y := by
  let e : (A → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ A := (WithLp.linearEquiv 2 ℂ (A → ℂ)).symm
  let V := W.map e.toLinearMap
  let Q : EuclideanSpace ℂ A →ₗ[ℂ] EuclideanSpace ℂ A :=
    V.subtype.comp V.orthogonalProjection.toLinearMap
  refine ⟨e.symm.toLinearMap.comp (Q.comp e.toLinearMap),?_,?_,?_⟩
  · intro y
    change e.symm (V.orthogonalProjection (e y)).val ∈ W
    obtain ⟨v,hv,he⟩ := (V.orthogonalProjection (e y)).property
    rw [← he]
    exact (show e.symm (e v) ∈ W by simpa)
  · intro y hy
    change e.symm (V.orthogonalProjection (e y)).val = y
    have H : e y ∈ V := ⟨y,hy,rfl⟩
    rw [orthogonalProjection_eq_self_iff.mpr H,e.symm_apply_apply]
  · have H (y) : mass y = ‖e y‖^2 := (PiLp.norm_sq_eq_of_L2 _ (e y)).symm
    intro y
    rw [H,H]
    change ‖e (e.symm (V.orthogonalProjection (e y)).val)‖^2 ≤ _
    rw [e.apply_symm_apply]
    have K := (V.orthogonalProjection.le_opNorm (e y)).trans
      (mul_le_of_le_one_left (norm_nonneg _) V.orthogonalProjection_norm_le)
    exact pow_le_pow_left₀ (norm_nonneg _) K 2
end Candidate
