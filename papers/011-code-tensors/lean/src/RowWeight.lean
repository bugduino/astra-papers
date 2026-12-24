import RowLinear
noncomputable section
namespace Candidate
open Finset MvPolynomial
open scoped Classical
variable {R Q : Type} [Fintype Q] [DecidableEq R] [DecidableEq Q]
variable (D : R → Q → Q → ℂ)

theorem rowLinear_coeff (x : R → Q) (S : Finset R) (p : Poly (R × Q)) :
    coeff (mark S x) (rowLinear D p) =
      ∑ y : S → Q, smallWeight (fun i a => D i a (x i)) S y * coeff (smallLabel S y) p := by
  induction S using Finset.induction_on generalizing p with
  | empty => simp [smallLabel,mark,smallWeight,rowLinear_base]
  | insert i S hi ih =>
    let v := fun i a => D i a (x i)
    let e := Equiv.ofBijective _ (peel_bijective (Q := Q) hi)
    have H : mark (insert i S) x = mark S x + Finsupp.single (i,x i) 1 :=
      by rw [mark,mark,sum_insert hi,add_comm]
    have h0 : mark S x (i,x i) = 0 := by simp [mark_apply,hi]
    rw [H,← coeff_fresh h0,rowLinear_deriv,ih]
    let F (z : Q × (S → Q)) := (v i z.1 * smallWeight v S z.2) *
      coeff (Finsupp.single (i,z.1) 1 + smallLabel S z.2) p
    trans ∑ z : Q × (S → Q), F z
    · rw [Fintype.sum_prod_type,sum_comm]
      apply sum_congr rfl
      intro y _
      rw [direction,coeff_sum,mul_sum]
      apply sum_congr rfl
      intro c _
      rw [coeff_smul,smul_eq_mul,coeff_fresh (small_off hi y c),add_comm (smallLabel S y)]
      unfold F v
      ring
    · rw [← Equiv.sum_comp e F]
      apply sum_congr rfl
      intro y _
      obtain ⟨hw,hl⟩ := peel_eq hi v y
      change F (e y) = smallWeight v _ _ * _
      rw [hw,hl]
      rfl

variable [Fintype R]
theorem rowLinear_measure (x : R → Q) (p : Poly (R × Q)) :
    measured (rowLinear D p) x = ∑ y : R → Q, (∏ i, D i (y i) (x i)) * measured p y := by
  change coeff (mark univ x) (rowLinear D p) = _
  rw [rowLinear_coeff]
  let e : (R → Q) ≃ (↥(univ : Finset R) → Q) :=
    ⟨fun y i => y i.val, fun y i => y ⟨i,mem_univ i⟩,fun _ => rfl,fun _ => rfl⟩
  rw [← Equiv.sum_comp e]
  apply sum_congr rfl
  intro y _
  have E : smallLabel univ (e y) = label y := by
    exact (mark_local univ y).symm
  rw [E]
  have F : smallWeight (fun i a => D i a (x i)) univ (e y) =
      ∏ i, D i (y i) (x i) := by
    rw [← prod_attach]
    rfl
  rw [F]
  rfl

end Candidate
