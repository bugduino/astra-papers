import PartitionSize
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {R : Type} [DecidableEq R]

/-- Allocate fresh omitted rows to blocks while multiplying their estimates. -/
theorem partition_budget (P : Finset (Finset R)) (I : Finset R) (k : Finset R → ℕ)
    (a b : Finset R → ℝ) (m : R → ℝ)
    (ma : ∀ i ∈ I, 1 ≤ m i)
    (aa : ∀ S ∈ P, 0 ≤ a S)
    (bb : ∀ S ∈ P, 0 ≤ b S)
    (localBound : ∀ S ∈ P, ∀ U ⊆ I, U.card = k S → a S ≤ b S * ∏ i ∈ U, m i)
    (size : ∑ S ∈ P, k S ≤ I.card) :
    (∏ S ∈ P, a S) ≤ (∏ S ∈ P, b S) * ∏ i ∈ I, m i := by
  induction P using Finset.induction_on generalizing I with
  | empty =>
    rw [prod_empty,prod_empty,one_mul,← prod_const_one (s := I)]
    exact prod_le_prod (fun _ _ => zero_le_one) ma
  | @insert S P hs ih =>
    rw [sum_insert hs] at size
    obtain ⟨U,hu,hc⟩ := exists_subset_card_eq (show k S ≤ I.card by omega)
    have H := ih (I \ U) (fun i hi => ma i (mem_sdiff.mp hi).1)
      (fun T ht => aa T (mem_insert_of_mem ht))
      (fun T ht => bb T (mem_insert_of_mem ht))
      (fun T ht V hv => localBound T (mem_insert_of_mem ht) V (hv.trans sdiff_subset))
      (by rw [card_sdiff hu]; omega)
    have h := localBound S (mem_insert_self _ _) U hu hc
    rw [prod_insert hs,prod_insert hs,← prod_sdiff hu]
    refine (mul_le_mul h H (prod_nonneg fun T ht => aa T (mem_insert_of_mem ht))
      ((aa S (mem_insert_self _ _)).trans h)).trans (le_of_eq ?_)
    ring
end Candidate
