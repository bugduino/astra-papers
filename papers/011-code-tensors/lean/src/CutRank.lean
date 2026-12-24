import CutCountATG
import Mathlib.Data.Matrix.Rank
noncomputable section
namespace Candidate.ATG
open Finset
open scoped Classical
variable {X Y Z : Type} [Fintype Z] [AddCommGroup Z] [AddCommGroup X] [AddCommGroup Y]
  (l : Z →+ X) (r : Z →+ Y)

variable (K : Type) [Field K] (a : X) (b : Y)

/-- Flattening of a subgroup or its translate, with the entire ambient
alphabets as indices. Unused rows and columns are kept. -/
def cut : Matrix X Y K := Matrix.of fun x y =>
  if ∃ t, l t = x-a ∧ r t = y-b then 1 else 0

def vector (B : ↥(states l r)) (y : Y) : K := if y-b ∈ B.val then 1 else 0

theorem at_row (z : Z) (B : ↥(states l r)) (e : columns l r z = B.val) :
    (cut l r K a b).row (l z+a) = vector l r K b B := by
  funext y
  simp only [Matrix.row,cut,Matrix.of_apply,add_sub_cancel_right,vector,← e,in_columns]

theorem basis_independent : LinearIndependent K (vector l r K b) := by
  apply Fintype.linearIndependent_iff.mpr
  intro f h B
  obtain ⟨z,hz⟩ := rep l r B
  have E := congrFun h (r z + b)
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,vector,
    add_sub_cancel_right] at E
  have hb : r z ∈ B.val := hz ▸ own l r z
  rw [sum_eq_single B] at E
  · simpa only [if_pos hb,mul_one] using E
  · intro C _ hc
    rw [if_neg (fun hy => hc (separated l r C B _ hy hb)),mul_zero]
  · simp

theorem span_rows :
    Submodule.span K (Set.range (cut l r K a b).row) =
      Submodule.span K (Set.range (vector l r K b)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    by_cases h : ∃ z, l z = x-a
    · obtain ⟨z,hz⟩ := h
      let B : ↥(states l r) := ⟨columns l r z,mem_image.mpr ⟨z,mem_univ _,rfl⟩⟩
      rw [← (eq_sub_iff_add_eq.mp hz),at_row l r K a b z B rfl]
      exact Submodule.subset_span (Set.mem_range_self B)
    · have E : (cut l r K a b).row x = 0 := by
        funext y
        exact if_neg (fun ⟨t,ht,_⟩ => h ⟨t,ht⟩)
      rw [E]
      exact Submodule.zero_mem _
  apply Submodule.span_le.mpr
  rintro _ ⟨B,rfl⟩
  obtain ⟨z,hz⟩ := rep l r B
  exact Submodule.subset_span ⟨_,at_row l r K a b z B hz⟩

variable [Fintype X] [Fintype Y]

/-- Appendix A, unsigned cut rank, with the denominator cleared. -/
theorem rank_formula (h : Joint l r) :
    (cut l r K a b).rank * Fintype.card Z =
      (univ.image l).card * (univ.image r).card := by
  rw [Matrix.rank_eq_finrank_span_row,span_rows,
    finrank_span_eq_card (basis_independent l r K b),Fintype.card_coe]
  exact state_size l r h
end Candidate.ATG
