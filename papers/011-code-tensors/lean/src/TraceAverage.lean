import Copies
noncomputable section
namespace Candidate.Mask
open Finset
open scoped ComplexConjugate
variable {X Y Q : Type} [Fintype X] [Fintype Y] [Fintype Q] [DecidableEq Q] {n : ℕ}

def contract (p : Law) (M : Block X Y Q n) (ω : sample Q n) (i : X) (j : Y) :=
  batch p n ω (M i j)

def momentCost (p : Law) (M : Block X Y Q n) : ℝ :=
  ∑ ω, sampleProb p ω * (traceSq (contract p M ω)).re

variable (p : Law)

theorem momentCost_nonneg (M : Block X Y Q n) : 0 ≤ momentCost p M := by
  apply sum_nonneg
  intro ω _
  rw [trace_energy,Complex.ofReal_re]
  exact mul_nonneg (prod_nonneg fun i _ => prob_nn p (ω i)) (mass_nn _)

theorem steps (M : Block X Y Q (n+1)) (t : sample Q n) :
    (∑ h, prob p h * (traceSq (contract p M (push h t))).re) =
     (traceSq (contract p (rightMove M) t)).re +
     (traceSq (contract p (leftMove M) t)).re +
     (p.θ⁻¹ - 2) * ∑ a, (traceSq (contract p (slice M a) t)).re := by
  have E := congrArg Complex.re (trace_recurrence p
    (fun i j a => contract p (slice M a) t i j))
  simp only [mean, Complex.re_sum, Complex.add_re, ← Complex.ofReal_inv,
    ← Complex.ofReal_ofNat, ← Complex.ofReal_sub, Complex.re_ofReal_mul] at E
  have D (h : Q → Fin 5) : contract p M (push h t) =
      fun i j => read p h (fun a => contract p (slice M a) t i j) := by
    funext i j
    exact batch_push p h t (M i j)
  simp_rw [D]
  exact E

theorem cost_recurrence (M : Block X Y Q (n+1)) :
    momentCost p M = momentCost p (rightMove M) + momentCost p (leftMove M) +
      (p.θ⁻¹ - 2) * ∑ a, momentCost p (slice M a) := by
  unfold momentCost
  rw [sum_push,sum_comm]
  conv_rhs =>
    arg 2
    arg 2
    rw [sum_comm]
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  simp only [sampleProb_push]
  conv_lhs =>
    arg 2
    ext h
    rw [mul_comm (prob p h),mul_assoc]
  rw [← mul_sum,steps,mul_add,mul_add,mul_left_comm (sampleProb p t) (p.θ⁻¹ - 2),mul_sum]

end Candidate.Mask
