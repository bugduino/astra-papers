import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Finite complex arrays. Every error estimate below uses the *whole*
Frobenius norm. In particular no error outside the code is discarded. -/
noncomputable section
namespace Candidate
open Finset
open scoped ComplexConjugate
variable {I : Type*} [Fintype I]

def mass (x : I → ℂ) : ℝ := ∑ i, ‖x i‖ ^ 2
def cross (x y : I → ℂ) : ℂ := ∑ i, conj (x i) * y i
def overlap (x y : I → ℂ) : ℝ := ∑ i, ‖x i‖ * ‖y i‖

theorem mass_nn (x : I → ℂ) : 0 ≤ mass x :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem overlap_nn (x y : I → ℂ) : 0 ≤ overlap x y :=
  sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)

theorem overlap_sq (x y : I → ℂ) : overlap x y ^ 2 ≤ mass x * mass y :=
  sum_mul_sq_le_sq_mul_sq _ _ _

theorem cross_le (x y : I → ℂ) : ‖cross x y‖ ≤ overlap x y := by
  refine (norm_sum_le _ _).trans ?_
  simp [overlap]

theorem mass_smul (x : I → ℂ) (z : ℂ) : mass (z • x) = ‖z‖^2 * mass x := by
  simp [mass, Finset.mul_sum, norm_mul, mul_pow]

theorem cross_smul (x y : I → ℂ) (z : ℂ) :
    cross (z • x) y = conj z * cross x y := by
  simp [cross, Finset.mul_sum, mul_assoc]

theorem mass_sub (x y : I → ℂ) :
    mass (x-y) = mass x + mass y - 2 * (cross x y).re := by
  simp only [mass, cross, Pi.sub_apply, Complex.re_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem cross_self (x : I → ℂ) : cross x x = (mass x : ℂ) := by
  simp [cross, mass, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]

/-- From squared cosine at most ε to a squared distance bound, including
the exceptional cases x=0 and y=0. -/
theorem residual {x y : I → ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ‖cross x y‖^2 ≤ ε * mass x * mass y) :
    (1 - ε) * mass x ≤ mass (x-y) := by
  rw [mass_sub]
  have h₁ := Complex.re_le_norm (cross x y)
  have h₂ : ε * mass x + mass y ≥ 0 := add_nonneg (mul_nonneg hε (mass_nn _)) (mass_nn _)
  have h₃ : 2*‖cross x y‖ ≤ ε * mass x + mass y := by
    by_contra! hbad
    have := mul_pos (sub_pos.mpr hbad) (show 0 < 2*‖cross x y‖ + (ε * mass x + mass y) by linarith)
    nlinarith [sq_nonneg (ε * mass x - mass y)]
  linarith

theorem signal {u err : I → ℂ} {a : ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ‖cross u err‖^2 ≤ ε * mass u * mass err) :
    (1 - ε) * ‖a‖^2 * mass u ≤ mass (a • u - err) := by
  rw [mul_assoc, ← mass_smul]
  apply residual hε
  rw [mass_smul, cross_smul, norm_mul, Complex.norm_conj, mul_pow]
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg ‖a‖)).trans (le_of_eq (by ring))

theorem mass_prod {J : Type*} [Fintype J] (x : I × J → ℂ) :
    mass x = ∑ i, mass (fun j => x (i,j)) := by
  simp [mass, Fintype.sum_prod_type]

end Candidate
