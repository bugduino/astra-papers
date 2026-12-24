import Fourth
import History

noncomputable section
namespace Candidate.Mask
open Finset
open scoped ComplexConjugate
variable {Q : Type} [Fintype Q] [DecidableEq Q] (p : Law)

def column (a : Q) (ω : Q → Fin 5) : ℂ :=
  (Real.sqrt (prob p ω) : ℂ) * conj (draw p (ω a))

theorem orthogonal (a b : Q) :
    cross (column p a) (column p b) = if a = b then 1 else 0 := by
  calc
    _ = mean p (fun ω => conj (draw p (ω b)) * draw p (ω a)) := by
      apply sum_congr rfl
      intro ω _
      simp only [column,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
      have E : (Real.sqrt (prob p ω) : ℂ)^2 = (prob p ω : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (prob_nn p _)]
      rw [← E]
      ring
    _ = _ := by rw [second]; simp [eq_comm]

def sparse : Draw Q (Q → Fin 5) := Draw.columns (column p) (orthogonal p)

theorem sparse_contraction (f : Q → ℂ) (ω : Q → Fin 5) :
    (sparse p).run f ω = (Real.sqrt (prob p ω) : ℂ) *
        ∑ a, conj (draw p (ω a)) * f a := by
  simp only [sparse,Draw.columns,column,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end Candidate.Mask
