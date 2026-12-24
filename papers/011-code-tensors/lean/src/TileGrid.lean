import Triangular
noncomputable section
namespace Candidate.Row.Net
open Finset
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {m : ℕ}

def edge (t : I → Fin m) (i j : I) : Fin (m+1) :=
  if j = i then (t j).succ else (t j).castSucc

omit [Fintype I] in
theorem edge_val (t : I → Fin m) (i j : I) :
    (edge t i j).val = (t j).val + if j = i then 1 else 0 := by
  by_cases h : j = i <;> simp [edge,h]

omit [Fintype I] in
theorem edge_inj (i : I) : Function.Injective (fun t : I → Fin m => edge t i) := by
  intro t s h
  funext j
  apply Fin.ext
  have E := congrArg Fin.val (congrFun h j)
  simp only [edge_val,add_left_inj] at E
  exact E

variable (o : I ↪ ℕ)
/-- The integer ordering alone suffices, even at tied geometric positions. -/
def time (t : I → Fin m) := ∑ i, (t i).val * o i

theorem time_edge (t : I → Fin m) (i : I) :
    time o (edge t i) = time o t + o i := by
  simp [time,edge_val,add_mul,sum_add_distrib,ite_mul]

theorem precedes (t : I → Fin m) (i : I) (s : I → Fin m) (j : I)
    (e : edge s j = edge t i) (h : o i < o j) : time o s < time o t := by
  have E := congrArg (time o) e
  rw [time_edge,time_edge] at E
  omega

end Candidate.Row.Net
