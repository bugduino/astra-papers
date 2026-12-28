import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Block elimination and multiplication along a shift in the explicit
matrices. No invertibility of a partially eliminated block is assumed
beyond the given inverse identity. -/
namespace ChowBlock
open Finset
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]

theorem eliminate (U : Y →ₗ[ℝ] X) (V : Z →ₗ[ℝ] X) (W : Y →ₗ[ℝ] Z)
    (A T : Z →ₗ[ℝ] Z) (R : X →ₗ[ℝ] Y) (F : Y →ₗ[ℝ] X)
    (inv : ∀ z, T (A z) = z) (cut : ∀ v, U v - V (T (W v)) = F v)
    (x : X) (y b : Y) (z : Z)
    (row₁ : x + U y + V z = 0)
    (row₂ : R x + y = b)
    (row₃ : W y + A z = 0) :
    z = -T (W y) ∧ x = -F y ∧ y - R (F y) = b := by
  have ez := congrArg T row₃
  rw [map_add,inv,map_zero] at ez
  have h : z = -T (W y) := eq_neg_of_add_eq_zero_right ez
  rw [h,map_neg,add_assoc,← sub_eq_add_neg,cut] at row₁
  have e := eq_neg_of_add_eq_zero_left row₁
  rw [e,map_neg,add_comm,← sub_eq_add_neg] at row₂
  exact ⟨h,e,row₂⟩

theorem borderline (B : Y →ₗ[ℝ] Y) (u : ℝ →ₗ[ℝ] Y) (v : Y →ₗ[ℝ] ℝ)
    (x : ℝ) (y b : Y)
    (h : x + v y = 0) (k : u x + (u (v y) - (2:ℝ) • B y) = b) :
    (-2:ℝ) • B y = b := by
  rw [eq_neg_of_add_eq_zero_left h,map_neg,sub_eq_add_neg,← add_assoc,neg_add_cancel,zero_add] at k
  rw [neg_smul,k]

theorem shifted (c x : ℕ → ℝ) (r : ℕ)
    (step : ∀ i < r, x i = c i * x (i+1)) :
    x 0 = (∏ i ∈ range r, c i) * x r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [ih (fun i hi => step i (Nat.lt_succ_of_lt hi)),prod_range_succ,
        step r (Nat.lt_succ_self _),mul_assoc]

theorem sign_row {I : Type} [Fintype I] (w a : I → ℝ) (L y : ℝ)
    (h : (∑ i, w i * a i) = y) (sum : ∑ i, |w i| = L) (hp : L ≠ 0) :
    (∑ i, |w i|/L * (if w i < 0 then -a i else a i)) = y/L ∧
       (∑ i, |w i|/L) = 1 := by
  constructor
  · rw [← h,div_eq_mul_inv,Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    split
    · rename_i hi; rw [abs_of_neg hi]; ring
    · rename_i hi; rw [abs_of_nonneg (not_lt.mp hi)]; ring
  simp only [div_eq_mul_inv,← Finset.sum_mul,sum,mul_inv_cancel₀ hp]

end
end ChowBlock
