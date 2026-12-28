import ThreeSlices
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Character definition of analytic rank

For a trilinear form, the complex average of any nontrivial additive
character equals the real probability that the first two arguments kill
the form. The two adjacent transpositions preserve the average, so they
also preserve the analytic rank used in the slice bounds.
-/

namespace ThreeSlices
noncomputable section
open Finset
open scoped Classical

variable {F U V W : Type} [Field F] [AddCommGroup U] [Module F U]
  [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

/-- Every finite field has a nontrivial complex additive character. -/
theorem exists_nontrivial_char (F : Type) [Field F] [Finite F] :
    ∃ χ : AddChar F ℂ, χ ≠ 1 := by
  obtain ⟨χ,hχ⟩ := AddChar.exists_apply_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0)
  exact ⟨χ, AddChar.ne_one_iff.mpr ⟨1,hχ⟩⟩

variable [Fintype W]

/-- A nonzero functional is onto. Its character pullback therefore
remains nontrivial and sums to zero by translation. -/
theorem char_sum_functional {χ : AddChar F ℂ} (hχ : χ ≠ 1) (l : W →ₗ[F] F) :
    ∑ w, χ (l w) = if l = 0 then (Fintype.card W : ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  have hw : ∃ w, l w ≠ 0 := by
    by_contra! hz
    exact h (LinearMap.ext hz)
  obtain ⟨w, hw⟩ := hw
  obtain ⟨x, hx⟩ := AddChar.ne_one_iff.mp hχ
  change ∑ w, (χ.compAddMonoidHom l.toAddMonoidHom) w = 0
  apply AddChar.sum_eq_zero_iff_ne_zero.mpr
  rw [← AddChar.one_eq_zero]
  apply AddChar.ne_one_iff.mpr
  refine ⟨(x / l w) • w, ?_⟩
  change χ (l ((x / l w) • w)) ≠ 1
  rwa [map_smul, smul_eq_mul, div_mul_cancel₀ _ hw]

variable [Fintype U] [Fintype V]

/-- Uniform average over all three inputs, with values in ℂ. -/
def charBias (T : U →ₗ[F] V →ₗ[F] W →ₗ[F] F) (χ : AddChar F ℂ) : ℂ :=
  (∑ u, ∑ v, ∑ w, χ (T u v w)) /
  ((Fintype.card U : ℂ) * Fintype.card V * Fintype.card W)

theorem charBias_eq_probability (T : U →ₗ[F] V →ₗ[F] W →ₗ[F] F)
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) :
    charBias T χ = ((mass T / ((Fintype.card U : ℝ) * Fintype.card V) : ℝ) : ℂ) := by
  have hs : (∑ u, ∑ v, ∑ w, χ (T u v w)) = (mass T : ℂ) * Fintype.card W := by
    unfold mass vol
    simp only [Complex.ofReal_sum, sum_mul, char_sum_functional hχ]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    split_ifs <;> simp
  rw [charBias, hs, mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  simp

/-- Two adjacent transpositions generate all permutations of the arguments. -/
theorem charBias_flip (T : U →ₗ[F] V →ₗ[F] W →ₗ[F] F) (χ : AddChar F ℂ) :
    charBias T.flip χ = charBias T χ := by
  unfold charBias
  simp only [LinearMap.flip_apply]
  rw [sum_comm, mul_comm (Fintype.card V : ℂ)]

theorem charBias_flip_last (T : U →ₗ[F] V →ₗ[F] W →ₗ[F] F) (χ : AddChar F ℂ) :
    charBias (LinearMap.lflip.comp T) χ = charBias T χ := by
  unfold charBias
  simp only [LinearMap.comp_apply, LinearMap.lflip_apply]
  rw [mul_right_comm (Fintype.card U : ℂ)]
  congr 1
  exact sum_congr rfl fun _ _ => sum_comm

variable [Fintype F]

/-- The paper's -log_q of the modulus of the character average. -/
theorem arank_eq_charBias (T : U →ₗ[F] V →ₗ[F] W →ₗ[F] F)
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) :
    arank T = -Real.log ‖charBias T χ‖ / Real.log (Fintype.card F) := by
  have hm := mass_pos T
  rw [charBias_eq_probability T hχ, Complex.norm_of_nonneg (by positivity), arank,
    ← Real.log_inv, inv_div]

/-- Together with arank_flip this gives permutation invariance. -/
theorem arank_flip_last (T : U →ₗ[F] V →ₗ[F] W →ₗ[F] F) :
    arank (LinearMap.lflip.comp T) = arank T := by
  obtain ⟨χ,hχ⟩ := exists_nontrivial_char F
  rw [arank_eq_charBias _ hχ, charBias_flip_last, arank_eq_charBias T hχ]

/-- Equivalent rank-moment formula. The inverse uses a natural power,
so there is no convention about complex exponentiation. -/
theorem charBias_eq_rank_average [FiniteDimensional F V]
    (T : U →ₗ[F] V →ₗ[F] W →ₗ[F] F) {χ : AddChar F ℂ} (hχ : χ ≠ 1) :
    charBias T χ =
      (((∑ u, ((Fintype.card F : ℝ) ^ rk (T u))⁻¹) / Fintype.card U : ℝ) : ℂ) := by
  have hv (u : U) : ((Fintype.card F : ℝ) ^ rk (T u))⁻¹ =
      vol (T u) / (Fintype.card V : ℝ) := by
    rw [← cardinal (T u), ← div_div, div_self (vol_pos _).ne', one_div]
  rw [charBias_eq_probability T hχ]
  simp_rw [hv, ← sum_div, div_div]
  rw [mul_comm (Fintype.card V : ℝ)]
  rfl

end
end ThreeSlices
