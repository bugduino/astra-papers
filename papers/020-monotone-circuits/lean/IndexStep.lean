import IndexPick
import Exclusion

/-! The width-game transition. The retained set is determined by the
intersection of cells rather than the intersection of index projections.
A changed pointer therefore forces a fresh query. -/
noncomputable section
namespace Comparison.Lifting
open Finset Depth
open scoped Classical
variable {I M B A : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
  [Fintype B] {R A₀ G₁ G r : ℝ} {N t k b q s : ℕ}
  {C T H W : Finset (I × M)} {X X' : Rows I M} {Y : Cols I M B}
  {S : (I → M) → Prop} {U : (I × M → B) → Prop}
  {f : (I → M) → ℝ} {g : (I × M → B) → ℝ}
  {Rel : (I → B) → A → Prop} {z : I → B}

def State (Rel : (I → B) → A → Prop) (s t : ℕ) (R G : ℝ)
    (X : Rows I M) (Y : Cols I M B) :=
  ∃ (C T : Finset (I × M)) (z : I → B), C.card ≤ s ∧ T.card ≤ t ∧
    Stable R G C T z X Y ∧ ¬ Win Rel s (dom C) z

theorem State.safe (h : State Rel s t R G X Y)
    (hn : Fintype.card (I × M) ≤ N) (hR : 0 < R)
    (hr : (Frag.rounds N : ℝ)*2^24 ≤ r*R) (hr1 : r ≤ 1)
    (hp : PostTest N r G I M B) : Safe (liftIndex Rel) X Y := by
  obtain ⟨C,T,z,hc,_,st,hbad⟩ := h
  intro a ha
  apply hbad
  refine .done (st.row.card.trans_le hc) a ?_
  intro w hw
  obtain ⟨x,y,hx,hy,he⟩ := st.completion hn hR hr hr1 hp w hw
  have hh := ha x y hx hy
  unfold liftIndex at hh
  rwa [funext he] at hh

omit [Fintype I] [Fintype M] [Fintype B] in
lemma reread (hc : C.card ≤ s) (h : ¬ Win Rel s (dom C) z)
    (hh : H.card ≤ s) : ∃ w, Agrees (dom (H ∩ C)) z w ∧ ¬ Win Rel s (dom H) w := by
  by_contra! h'
  apply h
  refine .erase (q := dom (H ∩ C)) (card_image_le.trans hc) (image_subset_image inter_subset_right) ?_
  exact Win.batch (q := dom H) (image_subset_image inter_subset_left) (card_image_le.trans hh)
    (fun w hw => h' w hw)

theorem index_step (hX : RowState A₀ H T X') (hk : H.card ≤ k) (hk' : k + q ≤ s)
    (hC : H ∩ T ⊆ C) (hW : H \ C ⊆ W)
    (hf : Frozen C T z Y) (hp : Frag.Post N r Y T W)
    (hs : C.card ≤ s) (hbad : ¬ Win Rel s (dom C) z)
    (hx : Inside X' S) (cert : Inside Y (Certificate U g G₁ b H))
    (hbox : Box X' Y f g) (sw : Switch I M B A₀ R G₁ G r b q t) :
    ∃ P Q, State Rel s t R G P Q ∧ Inside P S ∧ Inside Q U ∧ Box P Q f g := by
  obtain ⟨w,hw,hbad'⟩ := reread hs hbad (show H.card ≤ s by omega)
  have hd : Disjoint (H \ C) T := by
    refine disjoint_left.mpr fun a ha ht => (mem_sdiff.mp ha).2 ?_
    exact hC (mem_inter.mpr ⟨(mem_sdiff.mp ha).1,ht⟩)
  obtain ⟨Q,hfixed,hdom,hmask⟩ := hp (H \ C) hW hd (fun e => w e.1)
  have hy : SubLaw Q Y := fun y h => pos_of_mul_pos_right (h.trans_le (hdom y)) (by positivity)
  have hq : answers H w Q := by
    intro y h e he
    by_cases hce : e ∈ C
    · exact (hf.replies y (hy y h) e hce).trans
        (hw e.1 (mem_image_of_mem _ (mem_inter.mpr ⟨he,hce⟩)))
    · exact hfixed y h e (mem_sdiff.mpr ⟨he,hce⟩)
  have hq' := mask_enlarge hmask (show T ∪ (H \ C) ⊆ T ∪ H from
    union_subset_union (Subset.refl _) sdiff_subset)
  have route := sw H T w X' Q U g hX hq hq' fun y h => cert _ (hy y h)
  by_contra no
  apply hbad'
  apply route.to_win
  rintro p w' n ⟨hn,hs',C',T',P',Y',_,hp',_,ht,hsub,hst,y,hy',hY⟩
  have hwid : p.card ≤ s := by omega
  refine .erase hwid hp' ?_
  by_contra hno
  apply no
  refine ⟨P',Y',⟨C',T',w',hst.row.card.symm.trans_le ((card_le_card hp').trans hwid),
    ht,hst,hno⟩,fun x h => hx x (hsub x h),fun y h => (hY y h).1,?_⟩
  exact fun x y' h₁ h₂ =>
    (hbox x y (hsub x h₁) (hy y hy')).trans (hY y' h₂).2

end Comparison.Lifting
