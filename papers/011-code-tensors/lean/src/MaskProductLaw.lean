import MaskMoment
import Independent

noncomputable section
namespace Candidate.Mask
open Finset
open scoped Classical
variable {R A : Type} [Fintype R] [Fintype A]

def cells (ω : R → A → Fin 5) (i : R) : Finset A := univ.filter (fun a => ω i a ≠ 0)

def allProb (p : Law) (ω : R → A → Fin 5) : ℝ := ∏ i, prob p (ω i)

theorem allProb_nonneg (p : Law) (ω : R → A → Fin 5) :
    0 ≤ allProb p ω := prod_nonneg fun _ _ => prob_nn p _

theorem allProb_total (p : Law) : ∑ ω : R → A → Fin 5, allProb p ω = 1 := by
  unfold allProb
  rw [← Fintype.prod_sum (κ := fun _ : R => A → Fin 5) (fun _ x => prob p x)]
  simp [total]

variable [DecidableEq R] [DecidableEq A]

theorem cellLaw (p : Law) (K : Finset R) :
    Independent K p.θ (@allProb R A _ _ p) cells := by
  intro U
  let e (i : R) (a : A) (z : Fin 5) : ℝ :=
    if i ∈ K ∧ a ∈ U i ∧ z = 0 then 0 else 1
  let g (i : R) (a : A) (z : Fin 5) := weight p z * e i a z
  have E (ω : R → A → Fin 5) :
      requiredCells K U (cells ω) = ∏ i, ∏ a, e i a (ω i a) := by
    unfold requiredCells
    split
    · rename_i h
      symm
      refine prod_eq_one fun i _ => prod_eq_one fun a _ => if_neg ?_
      rintro ⟨hi,ha,hzero⟩
      exact (mem_filter.mp (h i hi ha)).2 hzero
    · rename_i h
      push_neg at h
      obtain ⟨i,hi,h⟩ := h
      obtain ⟨a,ha,hm⟩ := not_subset.mp h
      have eq : ω i a = 0 := by simpa [cells] using hm
      symm
      apply prod_eq_zero (mem_univ i)
      apply prod_eq_zero (mem_univ a)
      exact if_pos ⟨hi,ha,eq⟩
  have G (i : R) (a : A) :
      ∑ z, g i a z = if i ∈ K then (if a ∈ U i then p.θ else 1) else 1 := by
    by_cases h : i ∈ K
    · by_cases j : a ∈ U i
      · simp [g,e,h,j,Fin.sum_univ_succ,weight]; ring
      · simp [g,e,h,j,unit_weight]
    · simp [g,e,h,unit_weight]
  have H (i : R) : ∑ x : A → Fin 5, ∏ a, g i a (x a) =
      if i ∈ K then p.θ^(U i).card else 1 := by
    rw [← Fintype.prod_sum (g i)]
    simp_rw [G]
    by_cases hi : i ∈ K
    · simp only [hi,if_true,← prod_filter,filter_mem_eq_inter,univ_inter,prod_const]
    · simp [hi]
  calc
    _ = ∑ ω : R → A → Fin 5, ∏ i, ∏ a, g i a (ω i a) := by
      simp only [g,E,prod_mul_distrib,allProb,prob]
    _ = _ := by
      rw [← Fintype.prod_sum (κ := fun _ : R => A → Fin 5)
          (fun i x => ∏ a, g i a (x a))]
      simp_rw [H]
      rw [← prod_filter,filter_mem_eq_inter,univ_inter]
      rfl

end Candidate.Mask
