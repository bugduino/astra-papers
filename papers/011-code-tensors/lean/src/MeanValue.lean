import CodeAdaptive

/-! Interpretation of the finite-history arrays. The norm is the mean
squared norm of an ordinary contraction. The same probabilities occur
in the inner product of the two branches. -/
noncomputable section
namespace Candidate.Mask
open Finset
open scoped ComplexConjugate Classical
variable {Q A : Type} [Fintype Q] [Fintype A] [DecidableEq Q] {n : ℕ}

def output (v : Plan Q n) (x : Input Q A n) (ω : sample Q n) (a : A) :=
  consume (v ω) (x a)

theorem expected_inner (p : Law) (v w : Plan Q n) (x y : Input Q A n) :
    cross (branch p v x) (branch p w y) =
      ∑ ω, (sampleProb p ω : ℂ) * cross (output v x ω) (output w y ω) := by
  rw [cross_prod]
  apply sum_congr rfl
  intro ω _
  have E : (Real.sqrt (sampleProb p ω) : ℂ)^2 = (sampleProb p ω : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (sampleProb_nn p _)]
  simp only [branch,cross,output,map_mul,Complex.conj_ofReal,mul_sum]
  apply sum_congr rfl
  intro a _
  rw [← E]
  ring

theorem expected_mass (p : Law) (v : Plan Q n) (x : Input Q A n) :
    mass (branch p v x) = ∑ ω, sampleProb p ω * mass (output v x ω) := by
  apply Complex.ofReal_injective
  simp only [← cross_self,expected_inner,Complex.ofReal_sum,Complex.ofReal_mul]

omit [DecidableEq Q] in
theorem front_mass (x : Input Q A (n+1)) :
    mass (bare x) = energy (fun i a b => x a (push i b)) := by
  simp only [mass,bare,Fintype.sum_prod_type,energy]
  rw [sum_push]
  exact sum_congr rfl fun _ _ => sum_comm

end Candidate.Mask
