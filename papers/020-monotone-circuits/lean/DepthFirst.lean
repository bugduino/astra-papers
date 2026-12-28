import DepthBudget

/-! Initial grouping after a protocol split. The pointer set is
chosen before any reply, and every reply admits a masked posterior. -/
noncomputable section
namespace Comparison.Depth
open Finset Frag Real
open scoped Classical

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D]
    {R A γ r : ℝ} {μ : D → ℝ} {row : D → Finset V} {N : ℕ}

def Heavy (μ : D → ℝ) (row : D → Finset V) (A γ : ℝ) (x : D) (F : Finset V) :=
  ∃ G, G x ∧ Group μ row A G F ∧ 1-γ ≤ A^F.card * mass μ G

lemma heavy_mass (hc : Cap R μ row) (hm : ∑ x, μ x = 1) (hA : 0 < A)
    (hg : γ < 1) :
    γ ≤ mass μ (fun x => ∃ F, Heavy μ row A γ x F) := by
  by_contra! h
  let S := fun x => ∃ F, Heavy μ row A γ x F
  have hh : 1-γ < mass μ (fun x => ¬ S x) := by
    rw [mass_neg,hm]
    exact sub_lt_sub_left h _
  obtain ⟨G,F,hg',hs,hu⟩ := maximize hc.nn ((sub_pos.mpr hg).trans hh) hA row
  obtain ⟨x,_,hx⟩ := mass_pos hg'.pos
  exact hs x hx ⟨F,G,hx,hg',hh.le.trans hu⟩

lemma heavy_mask (hc : Cap R μ row) (hm : ∑ x, μ x = 1)
    (hR : 0 < R) (hA : 0 < A) (hg : 0 < γ) (hg' : γ < 1)
    (hn : Fintype.card V ≤ N) (hr : (rounds N : ℝ)*2^24 ≤ r*(R*γ)) (hr1 : r ≤ 1)
    {P : Finset V → Prop} (hp : fail r P ≤ 1/4) :
    ∃ G F W, Group μ row A G F ∧ 1-γ ≤ A^F.card * mass μ G ∧ F ⊆ W ∧ P W := by
  let S := fun x => ∃ F, Heavy μ row A γ x F
  have hs : γ ≤ mass μ S := heavy_mass hc hm hA hg'
  have hex (x) : ∃ F, S x → Heavy μ row A γ x F := by
    by_cases h : S x
    · obtain ⟨F,hF⟩ := h
      exact ⟨F,fun _ => hF⟩
    · exact ⟨∅,fun hx => (h hx).elim⟩
  choose F hF using hex
  have hcap : Cap (R*γ) (Frag.restrict μ S) F := by
    refine (cap_restrict hc hR hg hg'.le hs).shrink ?_
    intro x hx
    obtain ⟨G,hx,hG,_⟩ := hF x (restrict_pos hc.nn hx).2
    exact hG.common _ hx
  have hr0 : 0 < r := pos_of_mul_pos_left (lt_of_lt_of_le
    (by unfold rounds; positivity) hr) (by positivity)
  have hhit := hit hcap (restrict_sum (hg.trans_le hs)) (fun x _ => (card_le_univ _).trans hn)
    (by positivity) hr hr1
  have hw : ∃ W, Hit F (Frag.restrict μ S) W ∧ P W := by
    by_contra! hbad
    rw [fail_mass] at hhit hp
    have hh : mass (ber r) (Hit F (Frag.restrict μ S)) ≤ 1/4 :=
      (mass_subset (ber_nn hr0.le hr1) (fun W _ hh => hbad W hh)).trans hp
    rw [mass_neg _ (Hit _ _),ber_sum] at hhit
    linarith
  obtain ⟨W,⟨x,hx,hsub⟩,hp'⟩ := hw
  obtain ⟨G,_,hG,hm'⟩ := hF x (restrict_pos hc.nn hx).2
  exact ⟨G,F x,W,hG,hm',hsub,hp'⟩

variable {I M B : Type} [Fintype I] [Fintype M] [Fintype B]
  [DecidableEq I] [DecidableEq M]
  {C T F : Finset (I × M)} {z : I → B} {X : Rows I M}
  {Y : Cols I M B} {G : ℝ}

theorem RowState.take (h : RowState R C T X)
    {H : (I → M) → Prop} (hg : Group X.wt (free C) A H F) :
    Disjoint F T ∧ Disjoint F C ∧
    RowState A (C ∪ F) (T ∪ F) (given X H hg.pos) := by
  obtain ⟨x,hx,hG⟩ := mass_pos hg.pos
  have hsub := hg.common x hG
  refine ⟨Disjoint.mono_left hsub (h.off _ hx), (subset_sdiff.mp hsub).2, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨hy',hg'⟩ := restrict_pos X.nn hy
    exact union_subset (h.common _ hy') ((hg.common _ hg').trans sdiff_subset)
  · intro y hy
    have h' := h.off y (restrict_pos X.nn hy).1
    rw [disjoint_union_right]
    exact ⟨Disjoint.mono_left (sdiff_subset_sdiff (Subset.refl _) subset_union_left) h',
      Disjoint.mono_right subset_union_right sdiff_disjoint⟩
  · have he : free (C ∪ F) = Frag.rest (free C) F := by
      funext y
      ext v
      simp [free,Frag.rest,not_or,and_assoc]
    rw [he]
    exact hg.cap

theorem Frozen.subLaw {Q : Cols I M B} (h : Frozen C T z Y) (hs : SubLaw Q Y) :
    Frozen C T z Q := by
  obtain ⟨w,hw⟩ := h.fixed
  exact ⟨h.sub,⟨w,fun y hy => hw _ (hs y hy)⟩,fun y hy => h.replies _ (hs y hy)⟩

theorem Frozen.more {w : I → B} (h : Frozen C T z Y) (hw : Agrees (dom C) z w)
    (hf : answers F w Y) : Frozen (C ∪ F) (T ∪ F) w Y := by
  obtain ⟨v,hv⟩ := h.fixed
  refine ⟨union_subset_union h.sub (Subset.refl _),
    ⟨fun e => if e ∈ T then v e else w e.1, ?_⟩,?_⟩
  · intro y hy e he
    dsimp only
    split
    · next ht => exact hv _ hy _ ht
    · next ht => exact hf _ hy _ ((mem_union.mp he).resolve_left ht)
  · intro y hy e he
    rcases mem_union.mp he with he | he
    · exact (h.replies _ hy _ he).trans (hw _ (mem_image_of_mem Prod.fst he))
    · exact hf _ hy _ he

variable [Nonempty M] [Nonempty B]

omit [Nonempty M] in
theorem post_cost {Q : Cols I M B} (hN : 0 < N)
    (hQ : ∀ y, Q.wt y ≤ (N:ℝ)^(6*(F.card+1)) * Y.wt y) (T : Finset (I × M)) :
    Cost Y Q T.card (T ∪ F).card (6 * (F.card+1 : ℝ) * log N) := by
  apply cost_of_density _ (card_le_card subset_union_left)
  intro x
  rw [show (6:ℝ) * (F.card+1 : ℝ) = ((6*(F.card+1):ℕ):ℝ) by push_cast; rfl,
    exp_nat_mul,exp_log (by positivity)]
  exact hQ x

/-- After taking a half branch, query a pointer set F and record exact
deficiency charges. F depends on the chosen branch, never on replies. -/
theorem first_group (hx : RowState R C T X) (hy : Frozen C T z Y)
    (hsl : PatternSlack G Y T 2) (hR : 0 < R) (hA : 0 < A)
    (hg : 0 < γ) (hg' : γ < 1) (hn : Fintype.card (I × M) ≤ N) (hN : 0 < N)
    (hr : (rounds N : ℝ)*2^24 ≤ r*(R*γ)) (hr1 : r ≤ 1) (hp : PostTest N r G I M B) :
    ∃ (F : Finset (I × M)) (X' : Rows I M),
      RowState A (C ∪ F) (T ∪ F) X' ∧
      Cost X X' C.card (C ∪ F).card (-log (1-γ) - F.card * log ((Fintype.card M : ℝ)/A)) ∧
      ∀ w, Agrees (dom C) z w → ∃ Y' : Cols I M B,
        Frozen (C ∪ F) (T ∪ F) w Y' ∧ Mask r Y' (T ∪ F) ∧
        Cost Y Y' T.card (T ∪ F).card (6 * (F.card+1 : ℝ) * log N) := by
  obtain ⟨H,F,W,hgF,hm,hsub,hpost⟩ :=
    heavy_mask hx.cap X.total hR hA hg hg' hn hr hr1 (hp _ _ hsl)
  obtain ⟨hd,hc,hx'⟩ := hx.take hgF
  refine ⟨F,_,hx',?_,?_⟩
  · rw [card_union_of_disjoint hc.symm]
    exact restrict_cost hgF.pos hA (sub_pos.mpr hg') hm _
  · intro w hw
    obtain ⟨Q,hfixed,hdom,hmask⟩ := hpost F hsub hd (fun e => w e.1)
    have hcost := post_cost (F := F) hN hdom T
    exact ⟨Q,(hy.subLaw hcost.support).more hw hfixed,hmask,hcost⟩

end Comparison.Depth
