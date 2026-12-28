import DepthRates

/-! Row grouping for the first descent. We count the fragment itself
inside the common pointer set P. This allows a harmless second charge
for its queries and simplifies the cardinality account. -/
noncomputable section
namespace Comparison.Depth
open Finset Frag Real
open scoped Classical
variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D]
    {row : D → Finset V} {law : Law D} {R A : ℝ} {N L J : ℕ}

def suited (row : D → Finset V) (S F : Finset V) (i : D) :=
  F ⊆ row i ∧ Disjoint (row i \ F) S

def allocated (law : Law D) (row : D → Finset V) (A : ℝ) (N L : ℕ)
    (S F : Finset V) (i : D) :=
  ∃ H P, H i ∧ F ⊆ P ∧ Group law.wt row A H P ∧
    cut N (100*L) ≤ A^P.card * mass law.wt H ∧
    ∀ x, H x → Disjoint (row x \ P) S

def denied (law : Law D) (row : D → Finset V) (A : ℝ) (N L : ℕ)
    (S : Finset V) (i : D) :=
  ∃ F, F.card ≤ L ∧ suited row S F i ∧ ¬ allocated law row A N L S F i

lemma denied_mass (law : Law D) (row : D → Finset V)
    (hN : 2 ≤ N) (hn : Fintype.card V ≤ N) (hA : 1 ≤ A)
    (L : ℕ) (S : Finset V) :
    mass law.wt (denied law row A N L S) ≤ cut N (98*L) := by
  let bad (F : Finset V) (i : D) := suited row S F i ∧ ¬ allocated law row A N L S F i
  have hh (F) : mass law.wt (bad F) ≤ cut N (100*L) := by
    by_contra! h
    obtain ⟨H,T,hg,hs,hb⟩ := maximize law.nn ((cut_pos hN _).trans h)
      (zero_lt_one.trans_le hA) (Frag.rest row F)
    obtain ⟨i,_,hi⟩ := mass_pos hg.pos
    apply (hs i hi).2
    refine ⟨H,F ∪ T,hi,subset_union_left,⟨hg.pos,?_,?_⟩,?_,?_⟩
    · exact fun x hx => union_subset (hs _ hx).1.1 ((hg.common _ hx).trans sdiff_subset)
    · have hrest : Frag.rest row (F ∪ T) = Frag.rest (Frag.rest row F) T := by
        funext x; ext; simp [Frag.rest,not_or,and_assoc]
      rw [hrest]; exact hg.cap
    · exact (h.le.trans hb).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hA (card_le_card subset_union_right)) hg.pos.le)
    exact fun x hx => Disjoint.mono_left
      (sdiff_subset_sdiff (Subset.refl _) subset_union_left) (hs _ hx).1.2
  refine le_trans (mass_cover law.nn (small V L) bad ?_) ?_
  · rintro i _ ⟨F,hF,h⟩
    exact ⟨F,(mem_small _).mpr hF,h⟩
  refine (sum_le_sum (fun F _ => hh F)).trans ?_
  rw [sum_const,nsmul_eq_mul,show 100*L = 2*L + 98*L by omega]
  exact count_cut hN hn _ _

variable {I M : Type} [Fintype I] [Fintype M] [DecidableEq I] [DecidableEq M]
    [Nonempty M] {C T S F : Finset (I × M)} {X : Rows I M}

theorem RowState.select (hx : RowState R C T X)
    (hN : 2 ≤ N) (hA : 1 ≤ A) (ha : A ≤ R) (ham : A ≤ Fintype.card M)
    (hb : Budget R A (cut N (100*L)) J)
    {i : I → M} (hs : allocated X (free C) A N L S F i) :
    ∃ (P : Finset (I × M)) (X' : Rows I M), F ⊆ P ∧ P ⊆ free C i ∧ P.card ≤ J ∧
      RowState A (C ∪ P) (S ∪ P) X' ∧
      Cost X X' C.card (C ∪ P).card (-log (cut N (100*L))) := by
  obtain ⟨H,P,hi,hF,hg,hm,ho⟩ := hs
  obtain ⟨_,hd,hx'⟩ := hx.take hg
  have hA' := zero_lt_one.trans_le hA
  refine ⟨P,_,hF,hg.common _ hi,group_size hx.cap hg hm hA' ha (cut_pos hN _) hb,
    ⟨hx'.common,?_,hx'.cap⟩,?_⟩
  · intro j hj
    rw [disjoint_union_right]
    refine ⟨?_,(disjoint_union_right.mp (hx'.off j hj)).2⟩
    have hh := ho _ (restrict_pos X.nn hj).2
    exact Disjoint.mono_left (by
      intro e he
      simp only [free,Frag.rest,mem_sdiff,mem_union] at he ⊢
      tauto) hh
  · rw [card_union_of_disjoint hd.symm]
    exact (restrict_cost hg.pos hA' (cut_pos hN _) hm _).weaken
      (sub_le_self _ (mul_nonneg (by positivity) (log_nonneg ((one_le_div hA').mpr ham))))

end Comparison.Depth
