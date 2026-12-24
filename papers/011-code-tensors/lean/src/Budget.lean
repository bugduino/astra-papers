import CutCount
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {R A : Type} [Fintype R] [DecidableEq R]

theorem Partitions.per_split {k : ℕ} {cap : Finset R → ℕ}
    (enough : ∀ S, Proper S → k ≤ cap S)
    {x : ArrayOn R A} (h : Partitions k x) : PerCut cap x := by
  obtain ⟨ι,fi,p,c,hp,e⟩ := h
  choose s hs hg using hp
  let l := Fintype.equivFin ι
  let g := fun (S : Finset R) (j : Fin (cap S)) =>
    ∑ i, if s i = S ∧ (l i).val = j.val then p i else 0
  refine ⟨g,?_,?_⟩
  · intro S j
    by_cases H : ∃ i, s i = S ∧ (l i).val = j.val
    · obtain ⟨i,hi,hj⟩ := H
      have Eq : g S j = p i := by
        unfold g
        rw [sum_eq_single i,if_pos ⟨hi,hj⟩]
        · intro a _ ne
          exact if_neg (fun h => ne (l.injective (Fin.ext (h.2.trans hj.symm))))
        · simp
      rw [Eq,← hi]
      exact hg i
    · have Eq : g S j = 0 := sum_eq_zero fun i _ =>
        if_neg fun a => H ⟨i,a⟩
      rw [Eq]
      exact ⟨0,0,fun _ => by simp⟩
  · intro a
    rw [e]
    simp only [g,sum_apply]
    conv_rhs =>
      arg 2
      ext S
      rw [sum_comm]
    rw [sum_comm (s := univ.filter Proper)]
    apply sum_congr rfl
    intro i _
    rw [sum_eq_single (s i)]
    · let j : Fin (cap (s i)) := ⟨(l i).val, (l i).isLt.trans_le (c.trans (enough _ (hs i)))⟩
      rw [sum_eq_single j,if_pos ⟨rfl,rfl⟩]
      · intro b _ ne
        rw [if_neg (fun h => ne (Fin.ext h.2.symm))]
        rfl
      · simp
    · intro S _ ne
      apply sum_eq_zero
      intro b _
      rw [if_neg (fun h => ne h.1.symm)]
      rfl
    · simp [hs i]

end Candidate
