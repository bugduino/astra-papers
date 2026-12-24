import Mask
import Mathlib.Analysis.SpecialFunctions.Pow.Real
noncomputable section
namespace Candidate.Mask
open Finset
variable {R : Type}

theorem density_law (I : Finset R) (hi : 0 < I.card) (N : R → ℝ)
    {q : ℝ} (low : ∀ i ∈ I, 1 ≤ N i) (high : ∀ i ∈ I, N i ≤ q) :
    ∃ p : Law, 1 ≤ p.θ*q ∧ ∏ i ∈ I, p.θ * N i = 1 := by
  let M := ∏ i ∈ I, N i
  have B : 1 ≤ M := by
    have H := prod_le_prod (s := I) (f := fun _ => (1:ℝ)) (fun _ _ => le_rfl.trans zero_le_one) low
    simpa [M] using H
  have H : M ≤ q^I.card := by
    rw [← prod_const]
    exact prod_le_prod (fun i h => zero_le_one.trans (low i h)) high
  let θ := (M ^ ((I.card : ℝ)⁻¹))⁻¹
  have b : 0 < M := lt_of_lt_of_le zero_lt_one B
  have hp : 0 < θ := by unfold θ; positivity
  have hu : θ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_rpow B (by positivity))
  have hs : θ ^ I.card = M⁻¹ := by
    unfold θ; rw [inv_pow,← Real.rpow_mul_natCast b.le,inv_mul_cancel₀ (by positivity),
      Real.rpow_one]
  refine ⟨⟨θ,hp,hu⟩,?_,?_⟩
  · obtain ⟨i,im⟩ := card_pos.mp hi
    have hq := (low i im).trans (high i im)
    change 1 ≤ θ*q
    by_contra! h
    have hlt : (θ*q)^I.card < 1 := pow_lt_one₀ (by positivity) h hi.ne'
    rw [mul_pow,hs] at hlt
    exact (not_lt.mpr H) ((inv_mul_lt_iff₀ b).mp hlt |>.trans_le (mul_one M).le)
  · change ∏ i ∈ I, θ * N i = 1
    rw [prod_mul_distrib,prod_const,hs]
    exact inv_mul_cancel₀ b.ne'
end Candidate.Mask
