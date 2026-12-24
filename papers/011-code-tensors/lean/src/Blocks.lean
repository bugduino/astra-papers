import Spare
import SliceMass

noncomputable section
namespace Candidate
open Finset
open scoped Classical

theorem bounded_pair {A : Type} [Fintype A] {x y z : A → ℝ} {a b d : ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hz : ∀ i, 0 ≤ z i)
    (h : ∀ i, z i ^ 2 ≤ d) (hd : 0 ≤ d)
    (fx : ∑ i, x i ^ 2 ≤ a) (fy : ∑ i, y i ^ 2 ≤ b) :
    (∑ i, z i * (x i * y i)) ^ 2 ≤ d * (a * b) := by
  have E : ∑ i, z i * (x i * y i) ≤ Real.sqrt d * ∑ i, x i * y i := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (Real.le_sqrt_of_sq_le (h i)) (mul_nonneg (hx i) (hy i))
  have pos := sum_nonneg (s := univ) (fun i _ => mul_nonneg (hz i) (mul_nonneg (hx i) (hy i)))
  apply (pow_le_pow_left₀ pos E 2).trans
  rw [mul_pow,Real.sq_sqrt hd]
  apply mul_le_mul_of_nonneg_left _ hd
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  exact mul_le_mul fx fy (sum_nonneg fun _ _ => sq_nonneg _) ((sum_nonneg fun _ _ => sq_nonneg _).trans fx)

end Candidate
