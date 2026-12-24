import Arrays
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]

def neighbours (e : V → V → Prop) (i : V) := univ.filter (fun j => j ≠ i ∧ e i j)

theorem weighted_greedy (e : V → V → Prop) (hs : ∀ i j, e i j → e j i)
    (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) (d : ℕ) (S : Finset V)
    (small : ∀ i ∈ S, (neighbours e i).card ≤ d) :
    ∃ U : Finset V, U ⊆ S ∧ (∀ i ∈ U, ∀ j ∈ U, e i j → i=j) ∧
       ∑ i ∈ S, w i ≤ (d+1 : ℝ) * ∑ i ∈ U, w i := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases non : S.Nonempty
    · obtain ⟨i,hi,top⟩ := S.exists_max_image w non
      let F := insert i (neighbours e i)
      let T := S ∩ F
      have it : i ∈ T := mem_inter.mpr ⟨hi,mem_insert_self _ _⟩
      have ts : T ⊆ S := inter_subset_left
      have strict : S \ T ⊂ S :=
        ⟨sdiff_subset, fun h => (mem_sdiff.mp (h hi)).2 it⟩
      obtain ⟨U,hu,good,bound⟩ := ih _ strict (fun j hj => small j (sdiff_subset hj))
      have sep (j) (hj : j ∈ U) : j ≠ i ∧ ¬ e i j := by
        obtain ⟨a,b⟩ := mem_sdiff.mp (hu hj)
        have hji : j ≠ i := fun h => b (h.symm ▸ it)
        exact ⟨hji,fun h => b (mem_inter.mpr ⟨a,mem_insert_of_mem
          (mem_filter.mpr ⟨mem_univ _,hji,h⟩)⟩)⟩
      refine ⟨insert i U,insert_subset hi (hu.trans sdiff_subset),?_,?_⟩
      · intro j hj k hk E
        rcases mem_insert.mp hj with ej|hj' <;> rcases mem_insert.mp hk with ek|hk'
        · exact ej.trans ek.symm
        · subst j; exact ((sep _ hk').2 E).elim
        · subst k; exact ((sep _ hj').2 (hs _ _ E)).elim
        · exact good j hj' k hk' E
      · have cost : ∑ j ∈ T, w j ≤ (d+1 : ℝ) * w i := by
          have cnt : T.card ≤ d+1 := (card_le_card inter_subset_right).trans
            ((card_insert_le _ _).trans (Nat.add_le_add_right (small i hi) 1))
          apply (sum_le_sum (s := T) (fun j hj => top j (ts hj))).trans
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast cnt) (hw _)
        have miss : i ∉ U := fun h => (sep _ h).1 rfl
        rw [sum_insert miss,mul_add,← sum_sdiff ts,add_comm]
        exact add_le_add cost bound
    · rw [not_nonempty_iff_eq_empty.mp non]
      exact ⟨∅,by simp⟩
end Candidate
