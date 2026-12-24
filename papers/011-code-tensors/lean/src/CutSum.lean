import OrientedCut
import OrderChoice
import Mathlib.Tactic.Ring
noncomputable section
namespace Candidate.ATG
open Finset
open scoped Classical
open MeasureTheory
variable {I : Type} [Fintype I] [DecidableEq I] (v : Finset I → ℝ) (o : I ↪ ℕ)

def greedy (u : I → ℝ) := ∑ i, inc v o i * u i

omit [DecidableEq I] in
theorem steps (c u : I → ℝ) (t : ℝ) :
    ∑ i, c i * step (u i) t =
      (∑ i ∈ high u t, c i) - (∑ i, c i) * (if t < 0 then 1 else 0) := by
  simp only [step,mul_sub,sum_sub_distrib,high,sum_filter,sum_mul,mul_ite,mul_one,mul_zero]
  by_cases ht : t < 0 <;> simp [ht]

theorem cut_sum (p : I ↪ ℕ) (u : I → ℝ) (h0 : v ∅ = 0)
    (h : Descends o u) (k : Descends p (-u)) (t : ℝ) :
    v (high u t) + v (high u t)ᶜ - v univ =
    ∑ i, (inc v o i - inc v p i) * step (u i) t := by
  have E := sum_add_sum_compl (high u t) (inc v p)
  rw [below v p h0 u k,sum_all v p h0] at E
  simp only [sub_mul,sum_sub_distrib,steps,above v o h0 u h,sum_all v o h0,sum_all v p h0]
  linarith

omit [DecidableEq I] in
theorem steps_integrable (c u : I → ℝ) :
    Integrable (fun t => ∑ i, c i * step (u i) t) volume :=
  integrable_finset_sum _ (fun i _ => (step_integrable (u i)).const_mul (c i))

omit [DecidableEq I] in
theorem steps_integral (c u : I → ℝ) :
    (∫ t, ∑ i, c i * step (u i) t) = ∑ i, c i * u i := by
  rw [integral_finset_sum _ (fun i _ => (step_integrable (u i)).const_mul (c i))]
  simp only [integral_const_mul,step_integral]

theorem proj_order (p : I ↪ ℕ) (u : I → ℝ) (h0 : v ∅ = 0)
    (h : Descends o u) (k : Descends p (-u)) :
    (∫ t, v (high u t) + v (high u t)ᶜ - v univ) =
      greedy v o u + greedy v p (-u) := by
  simp_rw [cut_sum v o p u h0 h k]
  rw [steps_integral]
  simp only [greedy,sub_mul,sum_sub_distrib,Pi.neg_apply,mul_neg,neg_mul,sum_neg_distrib,add_mul,sum_add_distrib,sub_eq_add_neg]
end Candidate.ATG
