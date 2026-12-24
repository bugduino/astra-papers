import RowWeight
import FullCode

/-! A right endomorphism acts on the designated I index. Arrays in this
file store the input index first, so G(row,column) is stored at (column,row).
The substitution cost is independent of the matrix entries. -/
noncomputable section
namespace Candidate
open Finset MvPolynomial
open scoped Classical
variable {R S Q B : Type} [Fintype R] [Fintype S] [Fintype Q] [DecidableEq R]
  [DecidableEq S] [DecidableEq Q]
variable (D : S → Q → Q → ℂ)

def onColumns (x : (S → Q) × B → ℂ) (p : (S → Q) × B) :=
  ∑ y : S → Q, (∏ i, D i (y i) (p.1 i)) * x (y,p.2)

def padColumns (R : Type) : S ⊕ R → Q → Q → ℂ :=
  Sum.elim D (fun _ i j => if i = j then 1 else 0)

omit [Fintype Q] [DecidableEq R] in
theorem delta_product (x y : R → Q) :
    (∏ i, if x i = y i then (1:ℂ) else 0) = if x = y then 1 else 0 := by
  by_cases h : x = y
  · simp [h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  rw [if_neg h]
  exact prod_eq_zero (mem_univ i) (if_neg hi)

theorem table_end (p : Poly ((S ⊕ R) × Q)) :
    table (rowLinear (padColumns D R) p) = onColumns D (table p) := by
  funext z
  obtain ⟨a,b⟩ := z
  rw [table,rowLinear_measure,← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow S R Q).symm,
    Fintype.sum_prod_type,onColumns]
  apply sum_congr rfl
  intro y _
  simp only [Fintype.prod_sum_type]
  change (∑ w, ((∏ i, D i (y i) (a i)) *
    (∏ i, if w i = b i then (1:ℂ) else 0)) * table p (y,w)) = _
  simp [delta_product,mul_ite,ite_mul]

omit [DecidableEq Q] in
theorem onColumns_continuous : Continuous (onColumns (B := B) D) := by
  apply continuous_pi
  intro u
  exact continuous_finset_sum _ (fun i _ => continuous_const.mul (continuous_apply _))

theorem end_cost (s L : ℕ) :
    Set.MapsTo (onColumns D) (closure (sums S R Q s L)) (closure (sums S R Q s L)) := by
  apply Set.MapsTo.closure _ (onColumns_continuous D)
  intro x hx
  obtain ⟨ι,fi,p,hl,hp,E⟩ := hx
  refine ⟨ι,fi,fun i => rowLinear (padColumns D R) (p i),hl,
    fun i => rowLinear_cost _ (hp i),?_⟩
  intro z
  simp only [table_end,onColumns,E,mul_sum]
  rw [sum_comm]

omit [DecidableEq Q] in
theorem end_compress {T : Type} [Fintype T] (C : Cut (S → Q) T B)
    (x : (S → Q) × B → ℂ) :
    C.compressCols (onColumns D x) = onColumns D (C.compressCols x) := by
  funext z
  simp only [Cut.compressCols,Cut.compress,Cut.down,onColumns,div_eq_mul_inv,
    mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end Candidate
