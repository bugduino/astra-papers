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

/-! Finite inequalities for the proof of sharp probe bounds.
The matrix W below is an orthonormal transform with counting measure.
For the normalized Walsh transform divide each function by sqrt(card X)
before applying W to its vector of values. -/
namespace Study023
noncomputable section
open Finset
open scoped Classical
variable {I X Y : Type*} [Fintype I] [Fintype X] [Fintype Y]

def transform (W : X → Y → ℝ) (f : X → ℝ) (y : Y) := ∑ x, f x * W x y

theorem isometry (W : X → Y → ℝ)
    (orth : ∀ x z, ∑ y, W x y * W z y = if x = z then 1 else 0)
    (f g : X → ℝ) :
    ∑ y, transform W f y * transform W g y = ∑ x, f x * g x := by
  simp only [transform, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp only [mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ z, f x * g z * (∑ y, W x y * W z y) := by
      apply sum_congr rfl
      intro z _
      rw [mul_sum]
      apply sum_congr rfl
      intros
      ring
    _ = _ := by simp [orth]

theorem partition_energy (W : X → Y → ℝ)
    (orth : ∀ x z, ∑ y, W x y * W z y = if x = z then 1 else 0)
    (cell : X → I) (a : X → ℝ) (ha : ∑ x, a x ^ 2 = 1) :
    ∑ i, ∑ y, (transform W (fun x => if cell x = i then a x else 0) y)^2 = 1 := by
  simp_rw [sq, isometry W orth]
  rw [sum_comm]
  simpa [sq] using ha

/- The array H tests membership in the translated ball for a query tuple.
The assumptions encode support, total cell energy, and per-tuple energy. -/
theorem advice {Q Y : Type*} [Fintype Q] [Fintype Y]
    (C : I → Y → ℝ) (G : I → Q → Y → ℝ) (H : Q → Y → Prop)
    (p : ℝ) (hp : 0 ≤ p) (e : ∑ i, ∑ y, C i y ^ 2 = 1)
    (eg : ∀ i q, ∑ y, G i q y ^ 2 ≤ 1)
    (eh : ∀ y, ∑ q, (if H q y then (1:ℝ) else 0) ≤ p * Fintype.card Q)
    (hz : ∀ i q y, ¬ H q y → G i q y = 0) :
    (∑ i, ∑ q, ∑ y, C i y * G i q y)^2 ≤
        Fintype.card I * p * (Fintype.card Q : ℝ)^2 := by
   let f : I × Q × Y → ℝ := fun t => if H t.2.1 t.2.2 then C t.1 t.2.2 else 0
   let g : I × Q × Y → ℝ := fun t => G t.1 t.2.1 t.2.2
   have hf : ∑ t, f t ^ 2 ≤ p * Fintype.card Q := by
     simp only [Fintype.sum_prod_type, f]
     calc
       _ ≤ ∑ i, ∑ y, C i y ^ 2 * (p * Fintype.card Q) := by
         apply sum_le_sum
         intro i _
         rw [sum_comm]
         apply sum_le_sum
         intro y _
         apply le_trans _ (mul_le_mul_of_nonneg_left (eh y) (sq_nonneg _))
         rw [mul_sum]
         apply sum_le_sum
         intro q _
         by_cases h : H q y <;> simp [h]
       _ = _ := by simp_rw [← Finset.sum_mul]; rw [e,one_mul]
   have hg : ∑ t, g t ^ 2 ≤ (Fintype.card I : ℝ) * Fintype.card Q := by
     simp only [Fintype.sum_prod_type, g]
     calc
       _ ≤ ∑ _i : I, ∑ _q : Q, (1:ℝ) :=
         sum_le_sum fun i _ => sum_le_sum fun q _ => eg i q
       _ = _ := by simp
   have he : ∑ t, f t * g t = ∑ i, ∑ q, ∑ y, C i y * G i q y := by
     simp only [Fintype.sum_prod_type, f,g]
     refine sum_congr rfl fun i _ => sum_congr rfl fun q _ => sum_congr rfl fun y _ => ?_
     by_cases h : H q y
     · simp [h]
     · simp [hz i q y h]
   rw [← he]
   apply le_trans (sum_mul_sq_le_sq_mul_sq _ f g)
   apply le_trans (mul_le_mul hf hg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
   exact le_of_eq (by ring)


theorem contraction_budget (r e a d : ℕ) (small : 16*(a*e) ≤ r)
    (low : 4*d ≤ r) :
    11*r ≤ 16*(r-a*e-d) := by omega

theorem moment_step (h s R L b k : ℝ)
    (hR : 0 < R) (hL : 0 < L) (hh : 0 < h) (h3 : s*h ≤ k) :
    h*b/R ≤ L*(k/R) ∨ s*L < b := by
   by_cases f : s*L < b
   · exact .inr f
   left
   have h4 : b ≤ L*s := by linarith
   have h5 := mul_le_mul_of_nonneg_left h3 hL.le
   have h6 := mul_le_mul_of_nonneg_left h4 hh.le
   rw [← mul_div_assoc]
   apply (div_le_div_iff_of_pos_right hR).mpr
   nlinarith

theorem root_exponent (r h s R L b c : ℝ)
    (hR : 0 < R)
    (hL : 0 < L) (hr : 0 ≤ r) (hc : 0 ≤ c) (hh : 0 < h)
    (h1 : L*s ≤ 3*b) :
    c/12*(s*r/R) ≤ (c*(h*b/R)*r/(4*L))/h := by
   have hu := mul_le_mul_of_nonneg_left h1 (show 0 ≤ c*r*h by positivity)
   rw [le_div_iff₀ hh, le_div_iff₀ (by positivity : 0 < 4*L)]
   field_simp
   rw [div_le_div_iff₀ (by positivity) hR]
   nlinarith [mul_le_mul_of_nonneg_right hu hR.le]

theorem inductive_exponent (r h s R k c : ℝ) (hr : 0 ≤ r)
    (hc : 0 ≤ c) (hR : 0 < R) (h2 : k ≤ 2*s*h) :
    c/256*(k/R)*r ≤ h*(3*(c/12)*(s*r/R)/32) := by
   field_simp
   rw [div_le_div_iff₀ (by positivity) (by positivity)]
   nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ c*r*R)]


theorem atom_cost (K c t n R : ℝ)
    (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hc : K+5 ≤ c) :
    K*R - c*max R (n*t) ≤ -3*R-2*n*t := by
   have e := le_max_left R (n*t)
   have f := le_max_right R (n*t)
   nlinarith [mul_le_mul_of_nonneg_right hc (le_trans hR e),
     mul_le_mul_of_nonneg_left e hK]

theorem one_step (ε r t v : ℝ) (he : 0 ≤ ε) (hr : 0 ≤ r)
    (ht : t ≤ r) (hv : (1/2-ε)*(t-2*ε*r) ≤ v) :
    t/2 - 2*ε*r ≤ v := by
   nlinarith [mul_le_mul_of_nonneg_left ht he,
      mul_nonneg (sq_nonneg ε) hr]

theorem list_step (f : ℕ → ℝ) (s : ℕ) (u : ℝ) (hu : 0 ≤ u)
    (h : ∀ i < s, f i / 2 - 2*u ≤ f (i+1)) :
    f 0 / 2^s - 4*u ≤ f s := by
   induction s with
   | zero => simp only [pow_zero,div_one]; linarith
   | succ k ih =>
     have e := ih (fun i hi => h i (by omega))
     rw [pow_succ,← div_div]
     linarith [h k (Nat.lt_succ_self _)]

theorem output_rank (m e S t r L f : ℝ) (hS : (f-e/2)*m ≤ S)
    (ht : t ≤ (f-e)*m) (hr : S ≤ t+L*r) :
    e*m/2 ≤ L*r := by linarith


/-- On each fixed-advice collection of disjoint leaves, a uniform mass
fraction f for a correct answer suffices, even if some leaves are dropped. -/
theorem whole_output {J : Type*} [Fintype J] (a b : I → J → ℝ) (f : ℝ)
    (hf : 0 ≤ f) (mass : ∀ i, ∑ j, b i j ≤ 1)
    (leaf : ∀ i j, a i j ≤ f * b i j) :
    ∑ i, ∑ j, a i j ≤ (Fintype.card I : ℝ) * f := by
  calc
    _ ≤ ∑ _i : I, f := by
      apply sum_le_sum
      intro i _
      have h := mul_le_mul_of_nonneg_left (mass i) hf
      rw [mul_sum, mul_one] at h
      exact le_trans (sum_le_sum (fun j _ => leaf i j)) h
    _ = _ := by simp

/-- Credit g, cost c and a cutoff t. The pointwise bound on a paid run
is used only above t. All sums use a supplied probability mass w. -/
theorem expected_cost (w c g : X → ℝ) (t e : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hc : ∀ x, 0 ≤ c x)
    (ht : 0 ≤ t) (hg : ∀ x, g x ≤ 1)
    (cheap : ∑ x, w x * (if c x ≤ t then g x else 0) ≤ e) :
    t * ((∑ x, w x * g x) - e) ≤ ∑ x, w x * c x := by
  apply le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left cheap _) ht)
  rw [← sum_sub_distrib, mul_sum]
  apply sum_le_sum
  intro x _
  split_ifs with h
  · simpa using mul_nonneg (hw x) (hc x)
  · have u := mul_le_mul_of_nonneg_left (hg x) ht
    nlinarith [mul_le_mul_of_nonneg_left (show t * g x ≤ c x by linarith) (hw x)]

end
end Study023
