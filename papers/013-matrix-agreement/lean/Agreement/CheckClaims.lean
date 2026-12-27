import Agreement.Theorems
/-!
Second formulations of both headline results. They start with ordinary
functions, probabilities of entire successful pairs and matrix equalities,
and end with explicit arrays of linear forms. No internal rank, loss,
predictor or subspace-selection definitions occur in either statement.
-/
namespace Agreement.Review
noncomputable section
open Finset Module
open scoped Classical
variable {F Y : Type} [Field F] [Fintype F] [AddCommGroup Y] [Module F Y]
  {n w : ℕ} {ρ s : ℝ}

theorem agreement_count (H : Mat F n → Mat F n → Prop) :
    (uniformLaw (Mat F n)).success (uniformLaw (Mat F n)) H =
      (#{z : Mat F n × Mat F n | H z.1 z.2} : ℝ) / (Fintype.card (Mat F n):ℝ)^2 := by
  let N := (Fintype.card (Mat F n):ℝ)
  let p := uniformLaw (Mat F n)
  have he (A : Mat F n) : p.wt A * p.prob (univ.filter (H A)) =
      (∑ X, if H A X then (1:ℝ) else 0) / N^2 := by
    rw [sum_boole]
    change N⁻¹ * (∑ _X ∈ univ.filter (H A), N⁻¹) = _
    rw [sum_const,nsmul_eq_mul,div_eq_mul_inv,← inv_pow]
    ring
  change (∑ A, p.wt A * p.prob (univ.filter (H A))) = _
  simp_rw [he]
  rw [← sum_div,← Fintype.sum_prod_type (fun z : Mat F n × Mat F n => if H z.1 z.2 then (1:ℝ) else 0),
    sum_boole]

/-- Independently restated Theorem 1.1. -/
theorem uniform (f g : Fin w → Mat F n → F) (C : Fin w → Mat F n)
    (b c : Mat F n → Mat F n)
    (hn : 96 ≤ n) (hp : 0 < ρ)
    (win : ρ ≤ (#{z : Mat F n × Mat F n |
      b z.1 + c z.2 + (∑ i, (f i z.1 * g i z.2) • C i) = z.1*z.2} : ℝ) /
        (Fintype.card (Mat F n):ℝ)^2)
    (size : max 1 (Real.logb (Fintype.card F) (4/ρ)) ≤ (n:ℝ)^2/1024) :
    (n:ℝ)^2/4 ≤ (w:ℝ) ∧
    ∃ (r : ℕ) (u v : Fin r → (Mat F n →ₗ[F] F)) (D : Fin r → Mat F n),
      (r:ℝ) ≤ 24000*max 1 (Real.logb (Fintype.card F) (4/ρ))*w ∧
      ∀ A X, A*X = ∑ i, (u i A * v i X) • D i := by
  let P : Predictor F (Mat F n) n w := ⟨b,c,f,g,C⟩
  have ww : ρ ≤ (uniformLaw (Mat F n)).success (uniformLaw (Mat F n))
      (fun A X => P.eval A X = A*X) := by
    rw [agreement_count]
    refine win.trans ?_
    apply le_of_eq
    congr 3
    ext z
    simp only [mem_filter,P,Predictor.eval]
  obtain ⟨hw,hr⟩ := uniform_inputs P hn hp ww size
  obtain ⟨u,v,D,he⟩ := exact_at_rank F n
  exact ⟨hw,ordinaryRank F n,u,v,D,hr,he⟩

/-- Independently restated Theorem 2.1 using two lists of point masses. -/
theorem projected (f g : Fin w → Mat F n → F) (C : Fin w → Y) (b c : Mat F n → Y)
    (π : Mat F n →ₗ[F] Y) (sur : Function.Surjective π)
    (μ ν : Mat F n → ℝ) (pμ : ∀ A, 0 ≤ μ A) (pν : ∀ X, 0 ≤ ν X)
    (mμ : ∑ A, μ A = 1) (mν : ∑ X, ν X = 1)
    (ss : 0 < s) (s1 : s ≤ 1) (hp : 0 < ρ) (hn : 96/s ≤ (n:ℝ))
    (ok :
      let a := -Real.logb (Fintype.card F) (univ.sup' univ_nonempty μ) / (n:ℝ)^2
      let x := -Real.logb (Fintype.card F) (univ.sup' univ_nonempty ν) / (n:ℝ)^2
      let k := finrank F Y / (n:ℝ)^2
      let h := 1-s^2/128
      s ≤ a ∧ s ≤ x ∧ s ≤ k ∧ ((h ≤ a ∧ h ≤ x) ∨ (h ≤ a ∧ h ≤ k) ∨ (h ≤ x ∧ h ≤ k)))
    (win : ρ ≤ ∑ A, ∑ X, if b A + c X + (∑ i, (f i A * g i X) • C i) = π (A*X)
      then μ A * ν X else 0)
    (size : max 1 (Real.logb (Fintype.card F) (4/ρ)) ≤ s^2*(n:ℝ)^2/1024) :
    s*(n:ℝ)^2/4 ≤ (w:ℝ) ∧
    ∃ (r : ℕ) (u v : Fin r → (Mat F n →ₗ[F] F)) (D : Fin r → Mat F n),
      (r:ℝ) ≤ 24000/s^3*max 1 (Real.logb (Fintype.card F) (4/ρ))*w ∧
      ∀ A X, A*X = ∑ i, (u i A * v i X) • D i := by
  let P : Predictor F Y n w := ⟨b,c,f,g,C⟩
  let p : Law (Mat F n) := ⟨μ,pμ,mμ⟩
  let q : Law (Mat F n) := ⟨ν,pν,mν⟩
  have hw : ρ ≤ p.success q (P.hit π) := by
    simp only [Law.success,Law.prob,sum_filter,mul_sum,mul_ite,mul_zero]
    exact win
  obtain ⟨low,high⟩ := one_smaller P π sur p q ok ss s1 hn hp hw size
  obtain ⟨u,v,D,he⟩ := exact_at_rank F n
  refine ⟨low,ordinaryRank F n,u,v,D,?_,he⟩
  unfold cost Q at high
  convert high using 1
  ring
end
end Agreement.Review
