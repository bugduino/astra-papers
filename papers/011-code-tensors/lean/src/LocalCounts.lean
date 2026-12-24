import KeptCounts
noncomputable section
namespace Candidate.Box
open Finset Filter
open scoped Classical ComplexConjugate

variable {J K : Type} [Fintype J] [Fintype K]

def localSet (s : J × K → Bool) (j : J) :=
  univ.filter (fun t : K → Bool => number t = number (fun k => s (j,k)))

theorem sum_counts (s : J × K → Bool) :
    number s = ∑ j : J, number (fun k => s (j,k)) := by
  unfold number
  have H (X : Type) [Fintype X] (g : X → Bool) :
      (univ.filter fun i => g i = true).card = ∑ i, if g i then (1:ℕ) else 0 := by simp
  simp_rw [H]
  rw [Fintype.sum_prod_type]

def merge (s : J × K → Bool) (a : ∀ j, ↥(localSet s j)) (p : J × K) := (a p.1).val p.2

omit [Fintype J] in
theorem merge_inj (s : J × K → Bool) : Function.Injective (merge s) := by
  intro a b h
  funext j
  exact Subtype.ext (funext fun k => congrFun h (j,k))

theorem site_count (s : J × K → Bool) {d ε : ℝ} (H : ∀ U : Finset (J × K → Bool),
    (∀ a ∈ U, number a = number s) → U.card * d^number s ≤ ε) :
    (∏ j, (localSet s j).card * d^(number (fun k => s (j,k)))) ≤ ε := by
  let T := univ.image (merge s)
  have E : ∀ a ∈ T, number a = number s := by
    intro a ha
    obtain ⟨b,_,rfl⟩ := mem_image.mp ha
    rw [sum_counts,sum_counts s]
    exact sum_congr rfl fun j _ => (mem_filter.mp (b j).property).2
  specialize H T E
  unfold T at H
  rw [card_image_of_injective _ (merge_inj s),card_univ,Fintype.card_pi,sum_counts] at H
  simp only [Fintype.card_coe,Nat.cast_prod] at H
  rw [prod_mul_distrib,prod_pow_eq_pow_sum]
  exact H
end Candidate.Box
