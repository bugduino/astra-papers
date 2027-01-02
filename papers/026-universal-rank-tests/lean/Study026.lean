import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.GCongr
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Data.Complex.Basic

namespace Study026
noncomputable section
open Finset
open scoped Classical


open Matrix

open Module

variable {I J R S : Type*}

open Real


theorem splitCost (v x y : ℝ) (hv : 0<v) :
    (x+y)^2 ≤ (1+v)*x^2 + (1+1/v)*y^2 := by
  apply le_of_mul_le_mul_left _ hv
  field_simp
  nlinarith [sq_nonneg (v*x-y)]

theorem pairCost (v b D S diag μ : ℝ) (hD : 0 ≤ D)
    (hv : 0 ≤ v) (hv' : v ≤ 1/4)
    (hc : S ≤ (1+v)^2*D + (1+1/v)*b*μ)
    (hd : (1-v)*D ≤ diag) :
    S-diag ≤ 4*v*D+(1+1/v)*b*μ := by
  linarith [mul_nonneg (mul_nonneg hv (show 0 ≤ 1-v by linarith)) hD]

theorem diagonalClip [Fintype I] (e a : I → ℝ) (E : I → I → ℝ)
    (H : ℝ) (ha : ∀ i, a i ≤ H) (he : ∀ i, e i = E i i + a i) :
    ∑ i, (max (e i-H) 0)^2 ≤ ∑ i, ∑ j, (E i j)^2 := by
  apply sum_le_sum
  intro i _
  have h : max (e i-H) 0 ≤ |E i i| :=
    max_le (by linarith [le_abs_self (E i i),he i,ha i]) (abs_nonneg _)
  have hc := pow_le_pow_left₀ (le_max_right _ _) h 2
  rw [sq_abs] at hc
  exact hc.trans (single_le_sum (f:=fun j => (E i j)^2)
    (fun j _ => sq_nonneg _) (mem_univ i))

theorem iterError (n : ℕ) (u w e : ℕ → ℝ)
    (hu : u n = 0) (hw : w 0 = 1)
    (h : ∀ i < n, w i * u i ≤ w (i+1) * u (i+1) + e i) :
    u 0 ≤ ∑ i ∈ range n, e i := by
  let f := fun i => w i * u i
  have hh : ∑ i ∈ range n, (f i - f (i+1)) ≤ ∑ i ∈ range n, e i :=
    sum_le_sum fun i hi => sub_le_iff_le_add'.mpr (h i (mem_range.mp hi))
  rw [sum_range_sub' f n] at hh
  simpa [f,hu,hw] using hh

theorem errorStep (v W W' u u' D E : ℝ)
    (hv : 0 ≤ v) (hw : 0 ≤ W) (hw' : W ≤ 2)
    (he : W' = W * √(1+v)) (hd : 0 ≤ D) (hc : 0 ≤ E) (hc' : E ≤ 2*D)
    (hs : u ≤ √(1+v) * u' + √(8*v*E)) :
    W * u ≤ W' * u' + 8*√v * √D := by
  have hu : W*√(8*v*E) ≤ 8*√v*√D := by
    refine le_trans (mul_le_mul_of_nonneg_right hw' (sqrt_nonneg _)) ?_
    apply le_of_sq_le_sq _ (by positivity)
    simp only [mul_pow,sq_sqrt (by positivity : 0 ≤ 8*v*E),sq_sqrt hv,sq_sqrt hd]
    linarith [mul_le_mul_of_nonneg_left hc' hv]
  rw [he, mul_assoc]
  linarith [mul_le_mul_of_nonneg_left hs hw]

theorem summableError (n : ℕ) :
    ∑ i ∈ range n, 1 / ((i:ℝ)+1)^2 ≤ (2:ℝ) := by
  have h : ∀ k : ℕ, ∑ i ∈ range k, 1 / ((i:ℝ)+1)^2 ≤ 2 - 2/((k:ℝ)+1) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [sum_range_succ,Nat.cast_succ]
      have hu : 1/((k:ℝ)+1)^2 ≤ 2/((k:ℝ)+1) - 2/((k:ℝ)+1+1) := by
        have h1 : (0:ℝ) < k+1 := by positivity
        have h2 : (0:ℝ) < k+1+1 := by positivity
        rw [div_sub_div _ _ h1.ne' h2.ne']
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        nlinarith [Nat.cast_nonneg (α:=ℝ) k]
      linarith
  exact (h n).trans (sub_le_self _ (by positivity))


theorem blocksChebyshev (μ N : ℝ) (hm : 99/100 ≤ μ)
    (hn : 0 ≤ N) (hc : N * (μ-1/2)^2 ≤ 1/400) : N < 1/64 := by
  have hh : (49/100)^2 ≤ (μ-1/2)^2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
  linarith [mul_le_mul_of_nonneg_left hh hn]

theorem signCost (s p q : ℝ) (hs : 0 < s) (h : 3*s/4 ≤ q)
    (hc : q^2 ≤ p * (3*s^2)) : 3/16 ≤ p := by
  apply le_of_mul_le_mul_right _ (show 0 < s^2 from sq_pos_of_pos hs)
  linarith [pow_le_pow_left₀ (by positivity) h 2]

theorem successFraction : (1:ℝ)/64+(13/16)^24+1/17 < 1/10 := by norm_num

theorem scalarDensity (p u : ℝ) (hp : 9/10 ≤ p) (hu : 1/2 ≤ u) :
    1/(2:ℝ)^20 ≤ (p+u-1) * (1/300)^2 := by linarith

theorem clippedRank (D H a r : ℝ) (hd : 0 ≤ D) (ha : 0 ≤ a)
    (he : √D / 2^10 ≤ √D / 2^44 + a)
    (hr : a^2 ≤ H^2*r) : D ≤ 2^22 * H^2*r := by
  have h : √D ≤ 2^11 * a := by linarith
  have h' := pow_le_pow_left₀ (sqrt_nonneg D) h 2
  rw [sq_sqrt hd] at h'
  linarith

theorem powerTail (t ε : ℝ) (he : 0 < ε) (hl : ε/128 ≤ t) (hu : t ≤ ε/64) :
    - ε*t + 8*t^2 ≤ -ε^2/256 := by
  have ht : 0 ≤ t := by linarith
  linarith [sq_pos_of_pos he,mul_le_mul_of_nonneg_left hu ht,
    mul_le_mul_of_nonneg_left hl he.le]

theorem conditionalChoice [Fintype I] [Nonempty I] (f : I → ℚ) (u : ℚ)
    (h : ∑ i, f i = (Fintype.card I : ℚ) * u) : ∃ i, f i ≤ u := by
  by_contra! hh
  have hv : ∑ _i : I, u < ∑ i, f i :=
    sum_lt_sum_of_nonempty univ_nonempty (fun i _ => hh i)
  simp [h] at hv

theorem unionSum (s t : Finset (Finset I)) (C : Finset I)
    (f g : Finset I → ℤ) :
    (∑ A ∈ s, if A ⊆ C then f A else 0) *
    (∑ B ∈ t, if B ⊆ C then g B else 0) =
    ∑ A ∈ s, ∑ B ∈ t, if A ∪ B ⊆ C then f A * g B else 0 := by
  rw [sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl
  intro A _
  apply sum_congr rfl
  intro B _
  by_cases he : A ⊆ C <;> by_cases he' : B ⊆ C <;> simp [union_subset_iff, he, he']

theorem unionExponent (A B : Finset I) :
    A.card + B.card - (A∪B).card = (A∩B).card := by
  have h := card_union_add_card_inter A B
  omega

theorem mixSchedule (a t p : ℝ)
    (ha : a ≤ t+1) (hs : 4*t-5 ≤ p) : a - p/2 ≤ 7/2 - t := by linarith


/-- Bounds after averaging the two barrier scores and multiplying by m. -/
theorem barrierGap (v L U : ℝ) (hv : 0 < v) (hv' : v ≤ 1/256)
    (hl : 1-v-(1+v)*v/(1-v) ≤ L)
    (hu : U ≤ (1+v)*(1/(1+10*v)+v)) :
    4*v ≤ L-U := by
  have a : (1+v)*v/(1-v) ≤ 2*v := by
    rw [div_le_iff₀ (by linarith : 0 < 1-v)]
    nlinarith
  have b : 1/(1+10*v) ≤ 1-9*v := by
    rw [div_le_iff₀ (by positivity : 0 < 1+10*v)]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 1+v)]

theorem copyBudget (N t k v : ℝ) (hn : 0 ≤ N) (hv : v ≤ 1/256)
    (h : t ≤ (1+12*v)*N) (hk : k ≤ t+N) : k ≤ 4*N := by
  nlinarith

/-- Summing the m diagonal inequalities is essential. -/
theorem massTrace [Fintype I] [Fintype J] (w : I → ℝ) (r : I → J → ℝ)
    (u : ℝ) (hr : ∀ i, ∑ j, (r i j)^2 = 1)
    (hd : ∀ j, ∑ i, w i * (r i j)^2 ≤ u) :
    ∑ i, w i ≤ (Fintype.card J : ℝ) * u := by
  have h := sum_le_sum (s:=univ) (fun j _ => hd j)
  rw [sum_comm] at h
  simpa only [← mul_sum, hr, mul_one, sum_const, card_univ, nsmul_eq_mul] using h

theorem copyScale (c t s : ℝ) (hc : 0 < c) (h : t ≤ c)
    (hs : 0 ≤ s) (hss : s^2*c = 4*t) : s ≤ 2 := by
  by_contra! a
  nlinarith [mul_pos (show 0 < s^2-4 by nlinarith) hc]

theorem rounding (c K Q a s : ℝ) (hu : c ≤ 3*K)
    (hk : 0 < K) (hq : 0 < Q) (ha : 0 ≤ a) (hs : s ≤ 2)
    (hb : a ≤ s) (hr : s - a ≤ 1/Q) :
    c * (s^2 - a^2) / (4*K) ≤ 3/Q := by
  have u : (s-a)*(s+a) ≤ (1/Q)*4 :=
    mul_le_mul hr (by linarith) (by linarith) (by positivity)
  have e : s^2-a^2 ≤ 4/Q := by
    calc
      _ = (s-a)*(s+a) := by ring
      _ ≤ (1/Q)*4 := u
      _ = _ := by ring
  rw [div_le_iff₀ (by positivity : 0 < 4*K)]
  calc
    _ ≤ 3*K*(4/Q) := mul_le_mul hu e (by nlinarith) (by positivity)
    _ = _ := by ring


theorem weightedOverlap (v b τ D G H : ℝ)
    (hv : 0 < v) (hv' : v ≤ 1/4) (hD : 0 ≤ D)
    (ht : b = v^2*τ^2) (hh : H*τ^2 ≤ 2*D)
    (hg : G ≤ 4*v*D+(1+1/v)*(1+v)*b*H) : G ≤ 8*v*D := by
  rw [ht] at hg
  have eq : (1+1/v)*(1+v)*(v^2*τ^2)*H = v*(1+v)^2*(H*τ^2) := by
    field_simp
    ring
  rw [eq] at hg
  have h := mul_le_mul_of_nonneg_left hh (show 0 ≤ v*(1+v)^2 by positivity)
  have k : (1+v)^2 ≤ 2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left k (show 0 ≤ v*D by positivity)]

theorem clippedTrace (s H : ℝ) (hs : 0 ≤ s) (hh : 0 ≤ H) :
    (min s H)^2 ≤ H*s := by
  rcases le_total s H with h|h
  · rw [min_eq_left h]; nlinarith
  · rw [min_eq_right h]; nlinarith


end
end Study026
