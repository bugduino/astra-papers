import WordProjection

noncomputable section
namespace Candidate
open Finset
open scoped Classical ComplexConjugate

variable {W X Y : Type} [Fintype X] [Fintype Y]

/-- Substitution of the multiplicity and amplitude bounds for a single draw.
D can depend on the words. L is the amplitude cap and N denotes W in the paper. -/
theorem prefixRejection (V : Finset W) (a : W → X) (b : W → Y) (z : W → ℂ)
    (D : X × X → ℂ) {q N L F R : ℝ} {j : ℕ} (hq : 0 < q)
    (hn : 0 ≤ N) (hf : 0 ≤ F) (hr : 0 ≤ R)
    (rows : ∀ i, ((V.filter (fun w => a w = i)).card:ℝ) ≤ F*N/q)
    (cols : ∀ i, ((V.filter (fun w => b w = i)).card:ℝ) ≤ F)
    (cap : ∀ w ∈ V, ‖z w‖ ≤ L) (amp : L^2*N ≤ 4^j) (rank : mass D ≤ R) :
    mass (fun p : X × Y => wordAction V a b z (fun x => D (p.1,x)) p.2) ≤
      (R*4^j/q)*F^2 := by
  apply (wordProjection V a b z rows cols cap D (by positivity) hf).trans
  calc
    _ ≤ L^2 * (F*N/q) * F * R := mul_le_mul_of_nonneg_left rank (by positivity)
    _ = L^2*N * (R/q*F^2) := by ring
    _ ≤ 4^j * (R/q*F^2) := mul_le_mul_of_nonneg_right amp (by positivity)
    _ = _ := by ring

/-- A common probability space for all prefixes. No independence of the
envelope and the second branch is used. -/
theorem prefixLoss {ι Ω Z : Type} [Fintype ι] [Fintype Ω] [Fintype Z]
    (μ : Ω → ℝ) (nn : ∀ ω, 0 ≤ μ ω) (F : Ω → ℝ)
    (A B : ι → Ω → Z → ℂ) (s t : ℂ) (x y : ℝ) {R q : ℝ} {j : ℕ}
    (score : s-t = ∑ i, ∑ ω, (μ ω:ℂ) * cross (A i ω) (B i ω))
    (loss : x-y = ∑ i, ∑ ω, μ ω * mass (B i ω))
    (budget : ∀ i ω, mass (A i ω) ≤ (R*4^j/q)*F ω^2) :
    ‖s-t‖^2 ≤ (Fintype.card ι:ℝ) * (R*4^j/q) * (∑ ω, μ ω * F ω^2) * (x-y) := by
  let pack (C : ι → Ω → Z → ℂ) (p : ι × Ω × Z) :=
    (Real.sqrt (μ p.2.1):ℂ) * C p.1 p.2.1 p.2.2
  have E (ω) : Real.sqrt (μ ω) ^ 2 = μ ω := Real.sq_sqrt (nn ω)
  have E' (ω) : (Real.sqrt (μ ω):ℂ) * (Real.sqrt (μ ω):ℂ) = μ ω := by
    rw [← sq,← Complex.ofReal_pow,E]
  have norms (C : ι → Ω → Z → ℂ) :
      mass (pack C) = ∑ i, ∑ ω, μ ω * mass (C i ω) := by
    simp only [mass,pack,Fintype.sum_prod_type,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,mul_pow,sq_abs,E,mul_sum]
  have productEq : cross (pack A) (pack B) = s-t := by
    rw [score]
    simp only [cross,pack,Fintype.sum_prod_type,map_mul,Complex.conj_ofReal,mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro ω _
    apply sum_congr rfl
    intro z _
    rw [mul_mul_mul_comm,E']
  have H := cross_sq (pack A) (pack B)
  rw [productEq,norms,norms] at H
  rw [loss]
  apply H.trans
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ =>
    sum_nonneg fun ω _ => mul_nonneg (nn ω) (mass_nn _))
  calc
    _ ≤ ∑ _i : ι, ∑ ω, μ ω * ((R*4^j/q)*F ω^2) :=
      sum_le_sum fun i _ => sum_le_sum fun ω _ =>
        mul_le_mul_of_nonneg_left (budget i ω) (nn ω)
    _ = _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,mul_assoc]
      simp only [mul_sum]
      apply sum_congr rfl
      intro ω _
      ring
end Candidate
