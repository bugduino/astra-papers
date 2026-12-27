import Agreement.Restricted
import Agreement.Dimensions
import Agreement.OrdinaryRank

namespace Agreement
noncomputable section
open Finset Module
open scoped Classical
variable {F Y : Type} [Field F] [Fintype F] [AddCommGroup Y] [Module F Y] {n w : ℕ} {s ρ : ℝ}

/-- Theorem 2.1, with the three fractions as defined in the paper. -/
theorem one_smaller (P : Predictor F Y n w) (π : Mat F n →ₗ[F] Y)
    (sur : Function.Surjective π) (p q : Law (Mat F n))
    (frac : Fractions s (entropy p) (entropy q) (finrank F Y / (n:ℝ)^2))
    (sg : 0 < s) (s1 : s ≤ 1) (hn : 96/s ≤ (n:ℝ))
    (hp : 0 < ρ) (win : ρ ≤ p.success q (P.hit π))
    (budget : cost F ρ ≤ s^2*(n:ℝ)^2/1024) :
    s*(n:ℝ)^2/4 ≤ (w:ℝ) ∧ (ordinaryRank F n : ℝ) ≤ 24000*cost F ρ*w/s^3 := by
  letI : FiniteDimensional F Y := Module.Finite.of_surjective π sur
  have n0 : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) hn
  obtain ⟨wd,D,S,hd,hs,sol⟩ := section_three P π sur p q frac sg s1 hn hp win budget
  have t := to_trace π sur sol
  have ad : (entropy p - s/100)*(n:ℝ)^2 ≤ finrank F D := by
    have e := mul_le_mul_of_nonneg_right (show s^2 ≤ s by nlinarith) (sq_nonneg (n:ℝ))
    linarith only [hd,budget,e,mul_nonneg sg.le (sq_nonneg (n:ℝ))]
  have ac : ((finrank F Y:ℝ)/(n:ℝ)^2-s/100)*n^2 ≤ finrank F (orth (LinearMap.ker π)) := by
    have e := projection_dim π sur
    have d := dim_orth (LinearMap.ker π)
    have dd : (finrank F (LinearMap.ker π):ℝ) + finrank F (orth (LinearMap.ker π)) = (n:ℝ)*n :=
      by exact_mod_cast d
    rw [sub_mul,div_mul_cancel₀ _ (by positivity)]
    linarith only [e,dd,mul_nonneg sg.le (sq_nonneg (n:ℝ))]
  obtain ⟨j,h3,h4⟩ := copies sg s1
  have full := three_spaces t frac sg s1 hn ad hs ac h3 h4
  exact ⟨wd,(rank_le (from_trace full)).trans
    (final_price sg (le_trans zero_le_one (le_max_left 1 _)) (Nat.cast_nonneg w) h4)⟩

theorem uniform_entropy (F : Type) [Field F] [Fintype F] (hn : 0 < (n:ℝ)) :
    entropy (uniformLaw (Mat F n)) = 1 := by
  have hq := field_gt F
  have he : maxAtom (uniformLaw (Mat F n)) = (Fintype.card (Mat F n):ℝ)⁻¹ := by
    unfold maxAtom
    obtain ⟨i,_,e⟩ := exists_mem_eq_sup' univ_nonempty (uniformLaw (Mat F n)).wt
    exact e
  unfold entropy
  rw [he,Module.card_eq_pow_finrank (K:=F),dimMat,Nat.cast_pow,Real.logb_inv,neg_neg]
  change Real.logb (Q F) (Q F ^ (n*n)) / (n:ℝ)^2 = _
  rw [← Real.rpow_natCast, Real.logb_rpow (by linarith : 0 < Q F) hq.ne', Nat.cast_mul,sq,
    div_self (by positivity)]

/-- Theorem 1.1. The input matrices are independent and uniform and
success means equality of the whole matrix. -/
theorem uniform_inputs (P : Predictor F (Mat F n) n w)
    (hn : 96 ≤ n) (hp : 0 < ρ)
    (win : ρ ≤ (uniformLaw (Mat F n)).success (uniformLaw (Mat F n))
      (fun A X => P.eval A X = A*X))
    (budget : cost F ρ ≤ (n:ℝ)^2/1024) :
    (n:ℝ)^2/4 ≤ (w:ℝ) ∧ (ordinaryRank F n : ℝ) ≤ 24000*cost F ρ*w := by
  have hn' : 96 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  let p := uniformLaw (Mat F n)
  have f : Fractions 1 (entropy p) (entropy p) (finrank F (Mat F n) / (n:ℝ)^2) := by
    unfold p
    rw [uniform_entropy F hn0,dimMat,Nat.cast_mul,sq,div_self (by positivity)]
    norm_num [Fractions]
  have e := one_smaller P LinearMap.id (fun x => ⟨x,rfl⟩) p p f zero_lt_one le_rfl
    (by simpa using hn') hp win (by simpa using budget)
  simpa using e
end
end Agreement
