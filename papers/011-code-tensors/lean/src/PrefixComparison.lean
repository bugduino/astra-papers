import AllSurvivors
import PrefixLoss

noncomputable section
namespace Candidate
open Finset
open scoped Classical

/-- The survivor set can vary with the draw. Each restriction to a partial
code is tested against the same array of norm Y ω. The conclusion squares
the mean, so there is no square root in the statement. -/
theorem prefixComparison {Ω A B : Type} [Fintype Ω] [Fintype A] [Nonempty A] [DecidableEq B]
    {V : Ω → Type} [∀ ω, Fintype (V ω)] [∀ ω, DecidableEq (V ω)]
    (μ F Y : Ω → ℝ) (nn : ∀ ω, 0 ≤ μ ω) (hf : ∀ ω, 0 ≤ F ω) (hy : ∀ ω, 0 ≤ Y ω)
    (lab : (ω : Ω) → A → V ω → B) (w : (ω : Ω) → V ω → ℝ) (hw : ∀ ω i, 0 ≤ w ω i)
    (G : ℝ) (hg : 0 ≤ G)
    (fibres : ∀ ω a b, ((univ.filter fun i => lab ω a i = b).card:ℝ) ≤ F ω)
    (test : ∀ ω (S : Finset (V ω)),
      (∀ i ∈ S, ∀ j ∈ S, ∀ a, lab ω a i = lab ω a j → i = j) →
        ∑ i ∈ S, w ω i ≤ G * Y ω) :
    (∑ ω, μ ω * ∑ i, w ω i)^2 ≤
     ((Fintype.card A:ℝ)*G)^2 * (∑ ω, μ ω * F ω^2) * (∑ ω, μ ω * Y ω^2) := by
  let a := fun ω => Real.sqrt (μ ω) * F ω
  let b := fun ω => Real.sqrt (μ ω) * Y ω
  have E (ω) : Real.sqrt (μ ω) ^ 2 = μ ω := Real.sq_sqrt (nn ω)
  have H : (∑ ω, μ ω * ∑ i, w ω i) ≤
      ((Fintype.card A:ℝ)*G) * (∑ ω, a ω * b ω) := by
    rw [mul_sum]
    apply sum_le_sum
    intro ω _
    have c := allSurvivors (lab ω) (w ω) (hw ω) (hf ω) (mul_nonneg hg (hy ω))
      (fibres ω) (test ω)
    apply (mul_le_mul_of_nonneg_left c (nn ω)).trans
    unfold a b
    rw [mul_mul_mul_comm (Real.sqrt _),← sq,E]
    exact le_of_eq (by ring)
  apply (pow_le_pow_left₀ (sum_nonneg fun ω _ => mul_nonneg (nn ω)
    (sum_nonneg fun i _ => hw ω i)) H 2).trans
  rw [mul_pow,mul_assoc (((Fintype.card A:ℝ)*G)^2)]
  have CS := sum_mul_sq_le_sq_mul_sq univ a b
  have ha (ω) : a ω ^2 = μ ω * F ω^2 := by unfold a; rw [mul_pow,E]
  have hb (ω) : b ω ^2 = μ ω * Y ω^2 := by unfold b; rw [mul_pow,E]
  simp only [ha,hb] at CS
  exact mul_le_mul_of_nonneg_left CS (sq_nonneg _)
end Candidate
