import Mask

noncomputable section
namespace Candidate.Mask
open Finset
open scoped ComplexConjugate
variable {Q : Type} [Fintype Q] [DecidableEq Q] (p : Law)

def prob (ω : Q → Fin 5) : ℝ := ∏ i, weight p (ω i)

omit [DecidableEq Q] in
theorem prob_nn (ω : Q → Fin 5) : 0 ≤ prob p ω := prod_nonneg fun _ _ => weight_nn _ _

theorem total : ∑ ω : Q → Fin 5, prob p ω = 1 := by
  unfold prob
  rw [← Fintype.prod_sum (fun (_ : Q) i => weight p i)]
  simp [unit_weight]

def mean (f : (Q → Fin 5) → ℂ) : ℂ := ∑ ω, (prob p ω : ℂ) * f ω

theorem independent (a b : Q → ℕ) :
    mean p (fun ω => (∏ i, (conj (draw p (ω i)))^(a i)) *
      ∏ i, (draw p (ω i))^(b i)) = ∏ i, moment p (a i) (b i) := by
  unfold mean moment prob
  rw [Fintype.prod_sum]
  simp only [Complex.ofReal_prod,prod_mul_distrib,mul_assoc]

def hit (a i : Q) : ℕ := if i = a then 1 else 0
theorem isolate (x : Q → ℂ) (a : Q) : (∏ i, (x i)^(hit a i)) = x a := by
  rw [prod_eq_single_of_mem a (mem_univ _)]
  · simp [hit]
  · intro j _ hj
    simp [hit,hj]

theorem second (a b : Q) :
    mean p (fun ω => conj (draw p (ω a)) * draw p (ω b)) = if a = b then 1 else 0 := by
  have E := independent p (hit a) (hit b)
  simp_rw [isolate] at E
  rw [E]
  by_cases h : a = b
  · subst b
    rw [if_pos rfl]
    apply prod_eq_one
    intro i _
    have h : hit a i ≤ 1 := by unfold hit; split <;> omega
    rw [simple_moment _ _ _ (by omega) (by omega),if_pos rfl,if_neg (by omega)]
  · rw [if_neg h]
    apply prod_eq_zero (mem_univ a)
    simp [hit,h,simple_moment]
end Candidate.Mask
