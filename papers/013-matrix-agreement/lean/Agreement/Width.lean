import Agreement.Projection
import Agreement.Density

namespace Agreement
noncomputable section
open Finset Module
open scoped Classical

variable {F Y : Type} [Field F] [Fintype F] [AddCommGroup Y] [Module F Y]
  [FiniteDimensional F Y] {n w : ℕ} {a s ρ h k g : ℝ}

omit [Fintype F] [FiniteDimensional F Y] in
theorem projection_dim (π : Mat F n →ₗ[F] Y) (sur : Function.Surjective π) :
    (finrank F (LinearMap.ker π):ℝ) + finrank F Y = (n:ℝ)*n := by
  have he := π.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,dimMat,add_comm] at he
  exact_mod_cast he

theorem upper_common {t r : ℕ} (ht : (t:ℝ) ≤ s*n/2)
    (hr : (r:ℝ) + k*n*n ≤ (n:ℝ)*n)
    (sg : 0 < s) (s1 : s ≤ 1) (hk : 1 + s - s^2/128 ≤ g+k)
    (ha : 1 ≤ a) (budget : a ≤ s^2*n*n/1024) (small : (w:ℝ) < s*n*n/4) :
    ((n*t + r + w : ℕ) : ℝ) - ↑(0:ℕ) - g*n*n < -(3*a) := by
  push_cast
  have hm := rank_margin s g k sg.le s1 hk
  have hn := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n)
  have bd := mul_le_mul_of_nonneg_right hm (sq_nonneg (n:ℝ))
  have b1 := mul_le_mul_of_nonneg_right (show s^2 ≤ s by nlinarith) (sq_nonneg (n:ℝ))
  nlinarith only [hn,hr,small,bd,ha,budget,b1]

/-- First conclusion of Theorem 2.1, with the higher-entropy argument first.
The bounds on the atom masses need not be sharp. -/
theorem oriented_width (P : Predictor F Y n w) (π : Mat F n →ₗ[F] Y)
    (sur : Function.Surjective π) (p q : Law (Mat F n))
    (capA : ∀ A, p.wt A ≤ Q F ^ (-(h*n*n)))
    (capX : ∀ X, q.wt X ≤ Q F ^ (-(g*n*n)))
    (hk : k*n*n ≤ finrank F Y)
    (hh : 1-s^2/128 ≤ h) (hk' : 1+s-s^2/128 ≤ g+k)
    (sg : 0 < s) (s1 : s ≤ 1) (hn : 96 ≤ s*n)
    (hp : 0 < ρ) (win : ρ ≤ p.success q (P.hit π))
    (budget : cost F ρ ≤ s^2*n*n/1024) : s*n*n/4 ≤ (w:ℝ) := by
  by_contra! hsmall
  obtain ⟨A,B,T,ht,hT,hit⟩ :=
    frequent_pair p q _ hp win capA hn s1 hh budget (cost_bound F hp)
  have hc := P.common_count π A B T hit
  have hm := mass_bound F capX T 0 _ (by simpa only [pow_zero,mul_one] using hc :
      T.card * (Fintype.card F)^0 ≤ (Fintype.card F)^(n * nullity (A-B) + finrank F (LinearMap.ker π) + w))
  have hr : (finrank F (LinearMap.ker π):ℝ) + k*n*n ≤ (n:ℝ)*n := by
    linarith only [hk, projection_dim π sur]
  exact (not_lt_of_ge (hT.trans hm))
    (Real.rpow_lt_rpow_of_exponent_lt (field_gt F)
      (upper_common ht hr sg s1 hk' (le_max_left _ _) budget hsmall))

def uniformLaw (I : Type) [Fintype I] [Nonempty I] : Law I where
  wt _ := (Fintype.card I : ℝ)⁻¹
  pos _ := by positivity
  total := by
    simp only [sum_const,card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)

theorem uniform_cap (F : Type) [Field F] [Fintype F] (n : ℕ) (A : Mat F n) :
    (uniformLaw (Mat F n)).wt A ≤ Q F ^ (-((1:ℝ)*n*n)) := by
  have hq := field_gt F
  change (Fintype.card (Mat F n) : ℝ)⁻¹ ≤ _
  rw [Module.card_eq_pow_finrank (K := F),dimMat, Nat.cast_pow, Real.rpow_neg (by linarith : 0 ≤ Q F),
    one_mul, ← Nat.cast_mul,Real.rpow_natCast]
  exact le_rfl

/-- First conclusion of Theorem 1.1 with the exact logarithmic cost and constants. -/
theorem uniform_width (P : Predictor F (Mat F n) n w)
    (hn : 96 ≤ n) (hp : 0 < ρ)
    (win : ρ ≤ (uniformLaw (Mat F n)).success (uniformLaw (Mat F n)) (fun A X => P.eval A X = A*X))
    (budget : cost F ρ ≤ (n:ℝ)^2/1024) : (n:ℝ)^2/4 ≤ (w:ℝ) := by
  have d : (1:ℝ)*n*n ≤ finrank F (Mat F n) := by simp
  have h := oriented_width P (LinearMap.id : Mat F n →ₗ[F] Mat F n)
    (fun x => ⟨x,rfl⟩) _ _ (uniform_cap F n) (uniform_cap F n) d
    (s := 1) (by norm_num) (by norm_num) zero_lt_one le_rfl
    (by simpa using (show (96:ℝ) ≤ n by exact_mod_cast hn)) hp win
    (by simpa [sq] using budget)
  simpa [sq] using h
end
end Agreement
