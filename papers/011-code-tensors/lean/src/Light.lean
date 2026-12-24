import Selection
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {R : Type}

theorem light (I : Finset R) (w : R → ℝ) (hw : ∀ i ∈ I, 0 ≤ w i)
    (h : ∏ i ∈ I, w i ≤ 1) (k : ℕ) (hk : k ≤ I.card) :
    ∃ U ⊆ I, U.card = k ∧ ∏ i ∈ U, w i ≤ 1 := by
  by_cases eq : k = I.card
  · exact ⟨I,subset_rfl,eq.symm,h⟩
  by_cases all : ∀ i ∈ I, w i ≤ 1
  · obtain ⟨U,hu,hs⟩ := exists_subset_card_eq hk
    exact ⟨U,hu,hs,prod_le_one (fun i hi => hw i (hu hi)) (fun i hi => all i (hu hi))⟩
  push_neg at all
  obtain ⟨i,hi,lt⟩ := all
  rw [← mul_prod_erase _ _ hi] at h
  have pos := prod_nonneg (s := I.erase i) (fun j hj => hw j (mem_of_mem_erase hj))
  have h' := (le_mul_of_one_le_left pos lt.le).trans h
  obtain ⟨U,hs,hc,he⟩ := light (I.erase i) w (fun j hj => hw _ (mem_of_mem_erase hj)) h' k
    (by rw [card_erase_of_mem hi]; omega)
  exact ⟨U,hs.trans (erase_subset _ _),hc,he⟩
termination_by I.card
decreasing_by exact card_erase_lt_of_mem hi
end Candidate
