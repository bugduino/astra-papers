import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Rank
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace GridVerification
noncomputable section
open Finset Module

open scoped Classical

open Module Finset

theorem enough_light (n h b : ℕ) (hh : 6*h < n*n) (hb : b*n ≤ 2*h) :
    3*b < n := by
  by_contra! h
  nlinarith [Nat.mul_le_mul_right n h]

theorem three_stages (d h a b : ℕ) (hh : 54*h < d) (ha : a ≤ 3*h) (hb : b ≤ 3*a) :
    6*h < d ∧ 6*a < d ∧ 6*b < d := by omega

theorem inverse_splits {K U V W : Type} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (s : U →ₗ[K] V) (b : V →ₗ[K] U) (t : U →ₗ[K] W)
    (hs : ∀ x, s (b x) = x) (ht : ∀ x, t (b x) = 0) :
    (∀ x, t (x - b (s x)) = t x) ∧ (∀ x, b x - b (s (b x)) = 0) := by
  constructor
  · intro x
    rw [map_sub, ht, sub_zero]
  · intro x
    rw [hs, sub_self]

theorem basis_remainder {K U V : Type} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    (p : U →ₗ[K] V) (b : V →ₗ[K] U)
    (hs : ∀ x, p (b x) = x) (u : U) (hu : u ∈ LinearMap.range b) :
    b (p u) = u := by
  obtain ⟨x, rfl⟩ := hu
  rw [hs]

theorem quotient_loss {K V E W : Type} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [AddCommGroup W] [Module K W]
    (o : V →ₗ[K] W) (f : E →ₗ[K] V) (hf : Function.Injective f)
    (hz : ∀ x, o (f x) = 0) :
    finrank K (LinearMap.range o) + finrank K E ≤ finrank K V := by
  let g : E →ₗ[K] LinearMap.ker o :=
    f.codRestrict _ (fun x => LinearMap.mem_ker.mpr (hz x))
  have hg : Function.Injective g := fun x y h => hf (congrArg Subtype.val h)
  have he := LinearMap.finrank_le_finrank_of_injective hg
  have hd := o.finrank_range_add_finrank_ker
  omega

theorem pure_loss {K V : Type} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (u v : Submodule K V) (h : ℕ) (hu : finrank K V ≤ finrank K u + h) :
    finrank K v ≤ finrank K ↥(u ⊓ v) + h := by
  have hs := Submodule.finrank_sup_add_finrank_inf_eq u v
  have hq := (u ⊔ v).finrank_le
  omega

theorem mixed_modulo {K V W Z L : Type} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup Z] [Module K Z] [AddCommGroup L] [Module K L]
    (b : V →ₗ[K] L) (c : W →ₗ[K] L) (j : V →ₗ[K] Z)
    (y : W →ₗ[K] Z) (q : Z →ₗ[K] L)
    (h : ∀ x z, b x + c z = 0 → q (j x + y z) = 0)
    (x : V) (z w : W) (hc : b x + c z = c w) :
    q (j x + y z) = q (y w) := by
  have hp := h x (z-w) (by rw [map_sub, ← add_sub_assoc, hc, sub_self])
  rw [map_sub, ← add_sub_assoc, map_sub, sub_eq_zero] at hp
  exact hp

theorem joint_limit {K V W Z : Type} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup Z] [Module K Z]
    (d : V →ₗ[K] W) (q : W →ₗ[K] Z)
    (x u : V) (y v w : W) (he : y = d x + w) (hk : q (v-d u) = 0) :
    q ((y-v)-d (x-u)) = q w := by
  rw [he, map_sub d, show d x + w - v - (d x - d u) = w - (v - d u) by abel,
      map_sub, hk, sub_zero]

theorem per_cut {I : Type} (s : Finset I) (d k : ℕ) (g t : I → ℕ)
    (hd : ∑ i ∈ s, g i ≤ 2*d) (hk : ∀ i ∈ s, t i + 1 ≤ k) :
    ∑ i ∈ s, g i * 2^(t i) ≤ d * 2^k := by
  by_cases h : k = 0
  · have hs : s = ∅ := by
      ext i
      simp
      intro hi
      have := hk i hi
      omega
    simp [hs]
  calc
    _ ≤ ∑ i ∈ s, g i * 2^(k-1) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Nat.mul_le_mul_left
      have := hk i hi
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ = (∑ i ∈ s, g i) * 2^(k-1) := (Finset.sum_mul _ _ _).symm
    _ ≤ 2*d * 2^(k-1) := Nat.mul_le_mul_right _ hd
    _ = _ := by
      rw [mul_comm 2 d, mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]

theorem square_rank_loss (n r : ℤ) :
    3*n^2 ≤ 4*((n-r)^2+n*r) := by nlinarith [sq_nonneg (2*r-n)]

theorem pair_probability {I : Type} (s : Finset I) (p : I → ℝ) :
    (∑ i ∈ s, p i)^2 ≤ (s.card : ℝ) * ∑ i ∈ s, (p i)^2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) p

theorem stationary_chart (x y z a b : ℝ) (h : x*y = z) (hg : x*a = b) (t : ℝ) :
    x*(y+t*a) = z+t*b := by rw [← h, ← hg]; ring

theorem isolated_pair (x y z : ℝ) (h : x*y = z) (hy : (x+y)^2 = 2*z) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have hh : x^2 + y^2 = 0 := by linarith
  have hx : x = 0 := by nlinarith [sq_nonneg y]
  have hv : y = 0 := by nlinarith [sq_nonneg x]
  exact ⟨hx,hv,by rw [← h, hx, zero_mul]⟩

/-- Weighted comparison for any minimizer, including a nonisolated minimum. -/
theorem penalty_bounds (P e d d₀ : ℝ) (hp : 0 ≤ P) (he : 0 < e) (h : 0 ≤ d₀)
    (hc : P + e * d^2 ≤ e*d₀^2) :
    P ≤ e*d₀^2 ∧ d ≤ d₀ := by
  constructor
  · linarith [mul_nonneg he.le (sq_nonneg d)]
  · have hq : d^2 ≤ d₀^2 := (mul_le_mul_left he).mp (by linarith)
    nlinarith

/-- Truncating a three-leg Laurent decomposition at twice the pole bound. -/
theorem pole_cut (m i j l : ℤ)
    (hi : -m ≤ i) (hj : -m ≤ j) (hl : -m ≤ l)
    (h : 2*m < i ∨ 2*m < j ∨ 2*m < l) : 1 ≤ i+j+l := by omega

/-- Elimination of the directions invisible to both multiplicands.
    Outside the range, we retain only the complementary equations. -/
theorem solve_fiber {K V W U : Type} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup U] [Module K U]
    (D : V →ₗ[K] W) (S : W →ₗ[K] V) (C : W →ₗ[K] U)
    (left : ∀ v, S (D v) = v) (null : ∀ w, C w = 0 ↔ w ∈ LinearMap.range D)
    (r : W) (y : V) :
    D y = r ↔ C r = 0 ∧ y = S r := by
  constructor
  · intro h
    exact ⟨(null r).mpr ⟨y,h⟩, by rw [← h, left]⟩
  · rintro ⟨h, rfl⟩
    obtain ⟨v,hv⟩ := (null r).mp h
    rw [← hv, left]

/-- Kernel of the lifted Jacobian. Eliminating the residual variation gives
    a kernel vector of the derivative of the stationarity condition. -/
theorem lifted_kernel {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (A : V →ₗ[K] W) (B : W →ₗ[K] V)
    (T : V →ₗ[K] V) (h : ∀ v, T v + B (A v) = 0 → v = 0)
    (v : V) (w : W) (he : A v - w = 0) (hz : T v + B w = 0) :
    v = 0 ∧ w = 0 := by
  have hw := sub_eq_zero.mp he
  have hv := h v (by rw [hw]; exact hz)
  exact ⟨hv, by rw [← hw, hv, map_zero]⟩

/-- All six mixed monomials of a product, including the contribution
    of the quadratic output in the third leg. -/
theorem joint_polarization {K : Type} [CommRing K] (a b c d e f g h i o : K) :
    (a+b+c)*(d+e+f)*(g+h+(i+o)) - (a+b-c)*(d+e-f)*(g+h-(i+o))
      - (a-b+c)*(d-e+f)*(g-h+(i+o)) + (a-b-c)*(d-e-f)*(g-h-(i+o)) =
    4*((a*e+b*d)*i + f*(a*h+b*g) + c*(d*h+e*g) + (a*e+b*d)*o) := by
  ring

/-- The basis correction is compatible with a quadratic report. -/
theorem second_correction {K V W Z L : Type} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup Z] [Module K Z] [AddCommGroup L] [Module K L]
    (b : V →ₗ[K] L) (c : W →ₗ[K] L) (j : V →ₗ[K] Z)
    (y : W →ₗ[K] Z) (q : Z →ₗ[K] L)
    (h : ∀ x z, b x + c z = 0 → q (j x + y z) = 0)
    (x : V) (z w : W) (extra : Z) (hc : b x + c z = c w) :
    q (j x + y z + extra) = q (y w + extra) := by
  rw [map_add, mixed_modulo b c j y q h x z w hc, map_add]

theorem degree_budget (b t s : ℕ) (hb : b ≤ 2*s) (ht : t ≤ s) :
    2^(b+t) ≤ (8:ℕ)^s := by
  rw [show (8:ℕ) = 2^3 by decide, ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Add up the grid bounds after the quadratic cuts. -/
theorem sum_grid {I : Type} (S : Finset I) (d k : I → ℕ) (N : ℕ)
    (B M : ℝ) (hM : 2 ≤ M)
    (hd : ∑ i ∈ S, (d i : ℝ) * 2^(k i) ≤ B)
    (hk : ∀ i ∈ S, k i ≤ N) :
    ∑ i ∈ S, (d i : ℝ) * M^(k i) ≤ B * (M/2)^N := by
  have h : 1 ≤ M/2 := by linarith
  calc
    _ = ∑ i ∈ S, (d i : ℝ) * 2^(k i) * (M/2)^(k i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_assoc, ← mul_pow, show 2*(M/2) = M by ring]
    _ ≤ ∑ i ∈ S, (d i : ℝ) * 2^(k i) * (M/2)^N := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (hk i hi)) (by positivity)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hd (pow_nonneg (by linarith : 0 ≤ M/2) _)

theorem high_dimension (d k m : ℕ) (hd : 0 < d) (hm : m = (d+53)/54)
    (hk : 2*d < k+m) : 54*(2*d-k) < d := by omega

theorem threshold (b n s l : ℝ) (hb : 2 ≤ b)
    (h : n^2/54*(b-1) ≤ 3*s+l) (hl : 0 ≤ l) : n^2*b ≤ 324*(s+l) := by
  nlinarith [mul_nonneg (sq_nonneg n) (sub_nonneg.mpr hb)]

theorem two_threshold (n s l : ℝ) (hn : 2 ≤ n)
    (h : (3:ℝ)*n^2/4 - n ≤ 2*s+2*l) : n^2 ≤ 8*(s+l) := by nlinarith

theorem bit_tradeoff (b n s l a : ℝ) (hs : 0 ≤ s) (hl : 0 ≤ l)
    (hh : a ≤ 108*s ∨ n^2*b ≤ 324*(s+l) ∨ (b = 1 ∧ n^2 ≤ 8*(s+l))) :
    min a (n^2*b) ≤ 324*(s+l) := by
  rcases hh with h | h | ⟨rfl,h⟩
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

end
end GridVerification

#print axioms GridVerification.enough_light
#print axioms GridVerification.three_stages
#print axioms GridVerification.inverse_splits
#print axioms GridVerification.basis_remainder
#print axioms GridVerification.quotient_loss
#print axioms GridVerification.pure_loss
#print axioms GridVerification.mixed_modulo
#print axioms GridVerification.joint_limit
#print axioms GridVerification.per_cut
#print axioms GridVerification.square_rank_loss
#print axioms GridVerification.pair_probability
#print axioms GridVerification.stationary_chart
#print axioms GridVerification.isolated_pair
#print axioms GridVerification.penalty_bounds
#print axioms GridVerification.pole_cut
#print axioms GridVerification.solve_fiber
#print axioms GridVerification.lifted_kernel
#print axioms GridVerification.joint_polarization
#print axioms GridVerification.second_correction
#print axioms GridVerification.degree_budget
#print axioms GridVerification.sum_grid
#print axioms GridVerification.high_dimension
#print axioms GridVerification.threshold
#print axioms GridVerification.two_threshold
#print axioms GridVerification.bit_tradeoff
