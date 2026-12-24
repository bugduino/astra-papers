import Arrays
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Independent sparse fourth roots of unity. Probabilities are real.
We use density θ with a positive scale u satisfying θ u² = 1. -/
noncomputable section
namespace Candidate.Mask
open Finset
open scoped ComplexConjugate
structure Law where
  θ : ℝ
  pos : 0 < θ
  bound : θ ≤ 1

def Law.u (p : Law) : ℂ := (Real.sqrt p.θ : ℂ)⁻¹

def weight (p : Law) (i : Fin 5) : ℝ := if i = 0 then 1-p.θ else p.θ/4

def draw (p : Law) : Fin 5 → ℂ :=
  ![0, p.u, -p.u, Complex.I*p.u, -Complex.I*p.u]

theorem weight_nn (p : Law) (i : Fin 5) : 0 ≤ weight p i := by
  have := p.pos
  have := p.bound
  unfold weight
  split <;> linarith

theorem unit_weight (p : Law) : ∑ i, weight p i = 1 := by
  simp [Fin.sum_univ_succ,weight]
  ring

theorem u_real (p : Law) : conj p.u = p.u := by simp [Law.u]

theorem u_square (p : Law) : (p.θ : ℂ) * p.u^2 = 1 := by
  have ht := p.pos
  rw [Law.u,inv_pow,← Complex.ofReal_pow, Real.sq_sqrt ht.le]
  exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ht.ne')

def moment (p : Law) (a b : ℕ) :=
  ∑ i, (weight p i : ℂ) * (conj (draw p i))^a * (draw p i)^b

theorem simple_moment (p : Law) (a b : ℕ) (ha : a ≤ 2) (hb : b ≤ 2) :
    moment p a b = if a = b then (if a = 2 then (p.θ : ℂ)⁻¹ else 1) else 0 := by
  have hs := u_square p
  have hi : p.u ^ 2 = (p.θ : ℂ)⁻¹ := by
    apply inv_eq_of_mul_eq_one_right hs |>.symm
  have fourth : (p.θ : ℂ)*p.u^4 = (p.θ : ℂ)⁻¹ := by
    rw [show (4 : ℕ) = 2+2 from rfl, pow_add, ← mul_assoc,hs,one_mul,hi]
  have aa : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  have bb : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  rcases aa with rfl|rfl|rfl <;> rcases bb with rfl|rfl|rfl <;>
    simp [moment,Fin.sum_univ_succ,draw,weight,u_real,Complex.conj_I,
      mul_pow,Complex.I_sq] <;> try ring
  all_goals first | linear_combination hs - ((p.θ : ℂ)*p.u^2/2) * Complex.I_sq | linear_combination fourth

end Candidate.Mask
