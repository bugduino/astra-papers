import GreedyMass

noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {V A B : Type} [Fintype V] [DecidableEq V] [Fintype A] [Nonempty A] [DecidableEq B]

/-- Every surviving word is charged. The choices in A index half-projections.
The hypothesis on independent sets is the estimate to apply on one partial code. -/
theorem allSurvivors (lab : A → V → B) (w : V → ℝ) (hw : ∀ i, 0 ≤ w i)
    {F G : ℝ} (hf : 0 ≤ F) (hg : 0 ≤ G)
    (fibres : ∀ a b, ((univ.filter fun i => lab a i = b).card:ℝ) ≤ F)
    (partialCode : ∀ S : Finset V,
      (∀ i ∈ S, ∀ j ∈ S, ∀ a, lab a i = lab a j → i = j) → ∑ i ∈ S, w i ≤ G) :
    ∑ i, w i ≤ (Fintype.card A:ℝ) * F * G := by
  let e (i j : V) := ∃ a, lab a i = lab a j
  have sym : ∀ i j, e i j → e j i := by
    rintro i j ⟨a,h⟩
    exact ⟨a,h.symm⟩
  have bound (i : V) : ((neighbours e i).card:ℝ)+1 ≤ (Fintype.card A:ℝ)*F := by
    let T (a : A) := univ.filter (fun j => lab a j = lab a i)
    have sub : insert i (neighbours e i) ⊆ univ.biUnion T := by
      intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact mem_biUnion.mpr ⟨Classical.arbitrary A,mem_univ _,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
      have aux (E : V → V → Prop) (h : j ∈ neighbours E i) : E i j := (mem_filter.mp h).2.2
      obtain ⟨a,h⟩ := aux e hj
      exact mem_biUnion.mpr ⟨a,mem_univ _,mem_filter.mpr ⟨mem_univ _,h.symm⟩⟩
    have H := (card_le_card sub).trans card_biUnion_le
    rw [card_insert_of_not_mem (by simp [neighbours])] at H
    calc
      _ ≤ ∑ a, ((T a).card:ℝ) := by exact_mod_cast H
      _ ≤ ∑ _a : A, F := sum_le_sum fun a _ => fibres a (lab a i)
      _ = _ := by simp
  by_cases hv : (univ : Finset V).Nonempty
  · obtain ⟨v,_,top⟩ := exists_max_image univ (fun i => (neighbours e i).card) hv
    obtain ⟨S,_,good,h⟩ := weighted_greedy e sym w hw _ univ top
    have c := partialCode S (fun i hi j hj a eq => good i hi j hj ⟨a,eq⟩)
    exact h.trans (mul_le_mul (bound v) c (sum_nonneg fun i _ => hw i) (by positivity))
  · rw [not_nonempty_iff_eq_empty.mp hv,sum_empty]
    positivity
end Candidate
