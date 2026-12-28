import DepthFrame
import UnionCap

/-! Selection of the replacement pointers before any replies. We can
apply spread hitting to the union of the sampled row and the first mask,
since the posterior test rate is much larger than the first mask rate. -/
noncomputable section
namespace Comparison.Lifting
open Finset Frag Depth
open scoped Classical
variable {I M B : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
  [Fintype B] [Nonempty M] {R A G r q : ℝ} {N t k : ℕ}
  {C T : Finset (I × M)} {X : Rows I M} {Y : Cols I M B}
  {S : (I → M) → Prop} {f : (I → M) → ℝ}

theorem pick (h : RowState (R*(1/2)) C T X)
    (ht : T.card ≤ t) (hn : Fintype.card (I × M) ≤ N)
    (hgood : Inside X (fun x => S x ∧ ¬ exceptional pointers (Law.uniform (I → M)).wt
      f S q A t k x))
    (hR : 0 < R) (hq : 0 < q) (hq' : q ≤ 1) (hr : 0 < r) (hr' : r ≤ 1)
    (hcost : (rounds N:ℝ)*2^24 ≤ r*(((R*(1/2))⁻¹ + q)⁻¹ * (1/2)))
    (hp : fail r (Post N r Y T) ≤ 1/4) :
    ∃ (x : I → M) (H W : Finset (I × M)) (X' : Rows I M), 0 < X.wt x ∧
      H.card ≤ k ∧ RowState A H T X' ∧ H ∩ T ⊆ C ∧ H \ C ⊆ W ∧ Post N r Y T W ∧
      Inside X' (fun x' => S x' ∧ f x' ≤ f x) := by
  let μ := Law.uniform (I → M)
  let succ (a : (I → M) × Finset (I × M)) :=
    Frag.Win μ.wt pointers f S a.1 T A k (pointers a.1 ∪ (a.2 \ T))
  have hs : ∀ x, 0 < X.wt x → fail q (fun U => succ (x,U)) ≤ 1/10 := by
    intro x hx
    obtain ⟨hl,hh⟩ := hgood x hx
    exact le_of_not_gt fun h => hh ⟨hl,T,ht,h⟩
  let P := X.pair (Law.product (I × M) hq.le hq')
  have hm := joint_cut X hq hq' succ hs
  have hm' : 0 < mass P.wt succ := lt_of_lt_of_le (by norm_num) hm
  let L := P.cut hm'
  have hu := union_cap X h.cap hq hq'
  have hc := cap_restrict hu (by positivity) (by norm_num : (0:ℝ)<1/2) (by norm_num) hm
  let row (a : (I → M) × Finset (I × M)) := free C a.1 ∪ a.2
  have hh : fail r (Hit row L.wt) ≤ 1/20 := hit hc L.total
    (fun _ _ => (card_le_univ _).trans hn) (by positivity) hcost hr'
  have hex : ∃ W, Hit row L.wt W ∧ Post N r Y T W := by
    by_contra! hbad
    rw [fail_mass] at hp hh
    have hu := mass_subset (P := Hit row L.wt) (ber_nn hr.le hr') (fun W _ h => hbad W h)
    rw [mass_neg _ (Hit _ _),ber_sum] at hh
    linarith
  obtain ⟨W,⟨a,ha,haw⟩,hp⟩ := hex
  obtain ⟨hw,hA⟩ := restrict_pos P.nn ha
  have hx : 0 < X.wt a.1 := pos_of_mul_pos_left hw (ber_nn hq.le hq' _)
  obtain ⟨U,H,hg,hk,hH,h'⟩ := hA
  let X' := μ.cut hg.pos
  have hU (x') (h : 0 < X'.wt x') := (restrict_pos μ.nn h).2
  refine ⟨a.1,H,W,X',hx,hk,⟨fun x h => hg.common x (hU x h),fun x h =>
    (h' x (hU x h)).2.2,hg.cap⟩,?_,?_,hp,fun x h =>
      ⟨(h' x (hU x h)).1,(h' x (hU x h)).2.1⟩⟩
  · intro i hi
    obtain ⟨hi,ht⟩ := mem_inter.mp hi
    rcases mem_union.mp (hH hi) with he|he
    · by_contra hn
      exact disjoint_left.mp (h.off _ hx) (mem_sdiff.mpr ⟨he,hn⟩) ht
    · exact ((mem_sdiff.mp he).2 ht).elim
  · intro i hi
    obtain ⟨hi,hc⟩ := mem_sdiff.mp hi
    apply haw
    rcases mem_union.mp (hH hi) with he|he
    · exact mem_union_left _ (mem_sdiff.mpr ⟨he,hc⟩)
    · exact mem_union_right _ (mem_sdiff.mp he).1

omit [Nonempty M] in
lemma mask_enlarge {T T' : Finset (I × M)} (h : Mask r Y T) (ht : T ⊆ T') : Mask r Y T' := by
  obtain ⟨K,hn,hm,hc,ha⟩ := h
  refine ⟨K,hn,hm,hc,fun z y h i hi => ha z y h i ?_⟩
  obtain ⟨hi,h'⟩ := mem_sdiff.mp hi
  exact mem_sdiff.mpr ⟨hi,fun hh => h' (ht hh)⟩

end Comparison.Lifting
