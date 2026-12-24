import WeightCut
noncomputable section
namespace Candidate.Box
open Finset Filter
open scoped Classical ComplexConjugate

variable {ι : Type} [Fintype ι]

def number (s : ι → Bool) := (univ.filter fun i => s i = true).card

theorem weight_by_count (a b : ℝ) (s : ι → Bool) :
    weight a b s = a^(number s) * b^(Fintype.card ι - number s) := by
  have H := filter_card_add_filter_neg_card_eq_card (s := univ) (fun i => s i = true)
  rw [card_univ] at H
  rw [weight,prod_ite,prod_const,prod_const,number]
  congr 2
  omega

theorem same_class {p d : ℝ} {a b : ι → Bool} (ha : a ∈ keep ι p d)
    (e : number a = number b) : b ∈ keep ι p d := by
  simpa only [keep,mem_filter,mem_univ,weight_by_count,e] using ha

theorem count_budget {p d : ℝ} (hd : 0 ≤ d) {s : ι → Bool} (hs : s ∈ keep ι p d)
    (U : Finset (ι → Bool)) (h : ∀ a ∈ U, number a = number s) :
    U.card * d^(number s) ≤ ∑ a ∈ keep ι p d, weight d 1 a := by
  have E : U ⊆ keep ι p d := fun a ha => same_class hs (h a ha).symm
  have T : (∑ a ∈ U, weight d 1 a) = U.card * d^(number s) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro a ha
    rw [weight_by_count,h a ha,one_pow,mul_one]
  rw [← T]
  exact sum_le_sum_of_subset_of_nonneg E (fun a _ _ => weight_nn hd zero_le_one a)

end Candidate.Box
