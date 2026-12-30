import Arrays

noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {W X Y : Type} [Fintype X] [Fintype Y]

theorem repeatedMass (V : Finset W) (a : W → X) (f : X → ℂ) {R : ℝ}
    (rows : ∀ i, ((V.filter (fun w => a w = i)).card:ℝ) ≤ R) :
    (∑ w ∈ V, ‖f (a w)‖^2) ≤ R * mass f := by
  rw [← sum_fiberwise V a, mass, mul_sum]
  apply sum_le_sum
  intro i _
  calc
    _ = ∑ _w ∈ V.filter (fun w => a w = i), ‖f i‖^2 := by
      exact sum_congr rfl fun w hw => by rw [(mem_filter.mp hw).2]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (rows i) (sq_nonneg _)

/-- The points of V are words. Even the pair (a w,b w) can have multiplicity. -/
theorem wordSchur (V : Finset W) (a : W → X) (b : W → Y) (z : W → ℂ)
    {R S L : ℝ}
    (rows : ∀ i, ((V.filter (fun w => a w = i)).card:ℝ) ≤ R)
    (cols : ∀ i, ((V.filter (fun w => b w = i)).card:ℝ) ≤ S)
    (cap : ∀ w ∈ V, ‖z w‖ ≤ L) (f : X → ℂ) (g : Y → ℂ) :
    ‖∑ w ∈ V, z w * f (a w) * g (b w)‖^2 ≤
      L^2 * R * S * mass f * mass g := by
  have B : ‖∑ w ∈ V, z w * f (a w) * g (b w)‖ ≤
      L * ∑ w ∈ V, ‖f (a w)‖ * ‖g (b w)‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro w hw
    rw [norm_mul,norm_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (cap w hw) (norm_nonneg _)) (norm_nonneg _)
  have F := repeatedMass V a f rows
  have G := repeatedMass V b g cols
  have NN : 0 ≤ R * mass f := (sum_nonneg fun _ _ => sq_nonneg _).trans F
  refine (pow_le_pow_left₀ (norm_nonneg _) B 2).trans ?_
  rw [mul_pow,show L^2 * R * S * mass f * mass g =
    L^2 * ((R * mass f) * (S * mass g)) by ring]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine (sum_mul_sq_le_sq_mul_sq V (fun w => ‖f (a w)‖)
    (fun w => ‖g (b w)‖)).trans ?_
  exact mul_le_mul F G (sum_nonneg fun _ _ => sq_nonneg _) NN

end Candidate
