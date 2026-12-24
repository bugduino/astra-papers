import ContractRows
import Leibniz

/-! Free per-row linear substitutions in the original shared circuit. -/
noncomputable section
namespace Candidate
open Finset MvPolynomial
open scoped Classical
variable {R Q : Type} [Fintype Q] [DecidableEq R] [DecidableEq Q]
variable (D : R → Q → Q → ℂ)

def rowLinear : Poly (R × Q) →ₐ[ℂ] Poly (R × Q) :=
  aeval (fun u => ∑ a, D u.1 u.2 a • X (u.1,a))

omit [DecidableEq R] [DecidableEq Q] in
theorem rowLinear_X (i : R) (a : Q) :
    rowLinear D (X (i,a)) = ∑ b, D i a b • X (i,b) := aeval_X _ _

omit [DecidableEq R] [DecidableEq Q] in
theorem rowLinear_cost {p : Poly (R × Q)} {s : ℕ} (h : Costs s p) :
    Costs s (rowLinear D p) := by
  apply map_costs _ _ h
  rintro ⟨i,a⟩
  rw [rowLinear_X]
  exact Available.sum _ _ _ (fun b => .scale _ (.input _))

omit [DecidableEq R] [DecidableEq Q] in
theorem rowLinear_base (p : Poly (R × Q)) :
    coeff 0 (rowLinear D p) = coeff 0 p := by
  rw [← constantCoeff_eq]
  induction p using MvPolynomial.induction_on with
  | C a => simp [rowLinear]
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    obtain ⟨j,b⟩ := i
    simp [map_mul,rowLinear_X]

theorem rowLinear_deriv_X (i j : R) (a b : Q) :
    pderiv (i,a) (rowLinear D (X (j,b))) =
      rowLinear D (direction (fun c => (i,c)) (fun c => D i c a) (X (j,b))) := by
  rw [rowLinear_X,direction]
  by_cases h : i = j
  · subst j
    simp [pderiv_X,Pi.single_apply,ite_smul,smul_ite]
  · simp [pderiv_X,Pi.single_apply,h,Ne.symm h]

theorem rowLinear_deriv (i : R) (a : Q) (p : Poly (R × Q)) :
    pderiv (i,a) (rowLinear D p) =
      rowLinear D (direction (fun c => (i,c)) (fun c => D i c a) p) := by
  induction p using MvPolynomial.induction_on with
  | C x => simp [rowLinear,direction]
  | add p q hp hq =>
    rw [map_add,map_add,hp,hq,← map_add]
    simp [direction,smul_add,sum_add_distrib]
  | mul_X p i hp =>
    obtain ⟨j,b⟩ := i
    simp only [direction_mul,map_add,map_mul,pderiv_mul,hp,rowLinear_deriv_X]

end Candidate
