import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Orienting affine threshold data on one more sign coordinate.
The exact signed ratio, atom cap and aggregation in one class. -/
namespace ChowOrient
open Finset
noncomputable section
variable {I X : Type} [Fintype X]

def orient (f : (I → ℝ) → ℝ) (x : I → ℝ) : Option I → ℝ
  | none => f x
  | some i => f x * x i

theorem inject (f : (I → ℝ) → ℝ) (h : ∀ x, f x ≠ 0) : Function.Injective (orient f) := by
  intro x y he
  have a : f x = f y := congrFun he none
  funext i
  have hi : f x * x i = f y * y i := congrFun he (some i)
  rw [← a] at hi
  exact mul_left_cancel₀ (h x) hi

theorem atom (v g : ℝ) (hv : v = 1 ∨ v = -1) (hg : |g| ≤ 1) :
    |v-g| * v = v-g ∧ |v-g| ≤ 2 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hg
  rcases hv with rfl|rfl
  · rw [abs_of_nonneg (by linarith : 0 ≤ 1-g)]
    constructor <;> linarith
  rw [abs_of_nonpos (by linarith : -1-g ≤ 0)]
  constructor <;> linarith

theorem moments (f g w : X → ℝ) (m : ℝ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hg : ∀ i, |g i| ≤ 1) :
    4 * (∑ i, (m/4*|f i-g i|)*(f i*w i)) =
       (∑ i, m*f i*w i) - (∑ i, m*g i*w i) := by
  rw [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have h := (atom _ _ (hf i) (hg i)).1
  linear_combination m*w i*h

theorem grouping (f : ℝ) (g : X → ℝ) (c : X → ℝ)
    (h : f = 1 ∨ f = -1) (hg : ∀ i, |g i| ≤ 1) (hc : ∀ i, 0 ≤ c i) :
    |∑ i, c i*(f-g i)| = ∑ i, c i*|f-g i| := by
  rcases h with rfl|rfl
  · have a : ∀ i, 0 ≤ 1-g i := fun i => sub_nonneg.mpr (abs_le.mp (hg i)).2
    rw [abs_of_nonneg (sum_nonneg fun i _ => mul_nonneg (hc i) (a i))]
    exact sum_congr rfl fun i _ => by rw [abs_of_nonneg (a i)]
  have a : ∀ i, -1-g i ≤ 0 := fun i => sub_nonpos.mpr (abs_le.mp (hg i)).1
  rw [abs_of_nonpos (sum_nonpos fun i _ =>
    mul_nonpos_of_nonneg_of_nonpos (hc i) (a i)),← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by rw [abs_of_nonpos (a i),mul_neg]

end
end ChowOrient
