import SparseDraw

/-! Fourth moment for four arbitrary, possibly different, vectors.
This is before the trace sums are taken. -/
noncomputable section
namespace Candidate.Mask
open Finset
open scoped ComplexConjugate
variable {Q : Type} [Fintype Q] [DecidableEq Q] (p : Law)

def read (ω : Q → Fin 5) (x : Q → ℂ) := ∑ a, conj (draw p (ω a)) * x a

theorem mean_sum {ι : Type} [Fintype ι] (f : ι → (Q → Fin 5) → ℂ) :
    mean p (fun ω => ∑ i, f i ω) = ∑ i, mean p (f i) := by
  simp only [mean,mul_sum]
  rw [sum_comm]

theorem mean_linear (x y z u : Q → ℂ) :
    mean p (fun ω => read p ω x * conj (read p ω y) * read p ω z * conj (read p ω u)) =
    ∑ a, ∑ b, ∑ c, ∑ d, (x a * conj (y b) * z c * conj (u d)) *
      ((if a=b ∧ c=d then 1 else 0) + (if a=d ∧ c=b then 1 else 0) +
      (if a=b ∧ a=c ∧ a=d then (p.θ : ℂ)⁻¹ - 2 else 0)) := by
  have E (A B C D : Q → ℂ) :
      (∑ i,A i) * (∑ i,B i) * (∑ i,C i) * (∑ i,D i) =
      ∑ a, ∑ b, ∑ c, ∑ d, A a * B b * C c * D d := by
    simp only [← mul_sum,← sum_mul]
  simp only [read,map_sum,map_mul,starRingEnd_self_apply,E]
  simp_rw [mean_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro d _
  rw [← four p a b c d,mean,mean,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem pair_formula (x y z u : Q → ℂ) :
    mean p (fun ω => read p ω x * conj (read p ω y) * read p ω z * conj (read p ω u)) =
      (∑ a, ∑ c, x a * conj (y a) * z c * conj (u c)) +
      (∑ a, ∑ c, x a * conj (y c) * z c * conj (u a)) +
      ((p.θ : ℂ)⁻¹ - 2) * ∑ a, x a * conj (y a) * z a * conj (u a) := by
  rw [mean_linear]
  simp only [mul_add,mul_ite,mul_one,mul_zero,sum_add_distrib]
  congr 1
  · congr 1
    · simp [ite_and]
    · simp [ite_and]
  · simp [ite_and,mul_sum,mul_comm]

end Candidate.Mask
