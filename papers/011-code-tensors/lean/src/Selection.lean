import Arrays

/-! A selection lemma for Stage 538. It suffices to discard a
factor at most one whenever such a factor exists. -/
noncomputable section
namespace Candidate
open Finset
open scoped Classical

variable {R : Type} [DecidableEq R]
omit [DecidableEq R] in
theorem heavy (S : Finset R) (w : R → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i)
    (h : 1 ≤ ∏ i ∈ S, w i) (k : ℕ) (hk : k ≤ S.card) :
    ∃ W ⊆ S, W.card = k ∧ 1 ≤ ∏ i ∈ W, w i := by
  classical
  by_cases eq : k = S.card
  · exact ⟨S,subset_rfl,eq.symm,h⟩
  by_cases all : ∀ i ∈ S, 1 ≤ w i
  · obtain ⟨W,hw',hs⟩ := exists_subset_card_eq hk
    refine ⟨W,hw',hs,?_⟩
    calc
      (1 : ℝ) = ∏ _i ∈ W, (1 : ℝ) := by simp
      _ ≤ _ := prod_le_prod (fun _ _ => by norm_num) (fun i hi => all i (hw' hi))
  push_neg at all
  obtain ⟨i,hi,lt⟩ := all
  rw [← mul_prod_erase _ _ hi] at h
  have pos := prod_nonneg (s := S.erase i) (fun j hj => hw j (mem_of_mem_erase hj))
  have h' := h.trans (mul_le_of_le_one_left pos lt.le)
  obtain ⟨W,hw',hs,H⟩ := heavy (S.erase i) w (fun j hj => hw _ (mem_of_mem_erase hj)) h' k
    (by rw [card_erase_of_mem hi]; omega)
  exact ⟨W,hw'.trans (erase_subset _ _),hs,H⟩
termination_by S.card
decreasing_by exact card_erase_lt_of_mem hi

theorem allocation (I : Finset R) (w : R → ℝ) (hw : ∀ i ∈ I, 0 ≤ w i)
    (h : 1 ≤ ∏ i ∈ I, w i) (a b : ℕ) :
    ∃ U V W : Finset R,
      Disjoint U V ∧ Disjoint (U ∪ V) W ∧ (U ∪ V) ∪ W = I ∧
      U.card = min a I.card ∧ V.card = min b (I.card - U.card) ∧
      W.card = I.card - (a+b) ∧ 1 ≤ ∏ i ∈ W, w i := by
  obtain ⟨W,hs,hc,he⟩ := heavy I w hw h (I.card-(a+b)) (by omega)
  have size := card_sdiff hs
  obtain ⟨U,hu,uc⟩ := exists_subset_card_eq (show min a I.card ≤ (I \ W).card by omega)
  let V := (I \ W) \ U
  have uv : U ∪ V = I \ W := union_sdiff_of_subset hu
  refine ⟨U,V,W,disjoint_sdiff_self_right,?_,?_,uc,?_,hc,he⟩
  · rw [uv]
    exact sdiff_disjoint
  · rw [uv,sdiff_union_of_subset hs]
  · unfold V
    rw [card_sdiff hu]
    omega

theorem exponent_budget {x y j r l t u v w : ℕ} (ht : 1 ≤ t) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hl : l < r) (hr : j+t=r) (hs : x+y+l+j=2*r)
    (hu : u = min (r-l-x) j) (hv : v = min (r-l-y) (j-u))
    (hw : w = j-((r-l-x)+(r-l-y))) :
    let d := (r-(x+u+l)) + (r-(y+v+l))
    d+1 ≤ t ∧ l+d+1 ≤ t+w := by
  dsimp only
  omega

end Candidate
