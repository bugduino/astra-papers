import IndexStep

/-! Simulate the DAG in the width game. We work contrapositively: a
state from which the player cannot win cannot fit the root rectangle. -/
noncomputable section
namespace Comparison.Lifting
open Finset Depth
open scoped Classical
variable {I M B A L : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
  [Fintype B] [Nonempty M] [Nonempty B] [Fintype L]
  {R A₀ G₁ G r p δ ρ : ℝ} {N t k b q s : ℕ}
  {C T H W : Finset (I × M)} {X X' : Rows I M} {Y : Cols I M B}
  {Rel : (I → B) → A → Prop} {z : I → B}

omit [Nonempty M] [Nonempty B] in
lemma condition_half (h : Pattern G Y T) {U : (I × M → B) → Prop}
    (hu : 1/2 ≤ Frag.mass Y.wt U) :
    PatternSlack G (Y.cut (show 0 < Frag.mass Y.wt U from lt_of_lt_of_le (by norm_num) hu)) T 2 := by
  intro F hf w
  have hh := h F hf w
  have hp := (Frag.mass_nn Y.nn _).trans hh
  change Frag.mass (Frag.restrict Y.wt U) _ ≤ _
  rw [Frag.restrict_mass,div_le_iff₀ (lt_of_lt_of_le (by norm_num) hu)]
  apply (Frag.mass_subset Y.nn (Q := fun y => ∀ e ∈ F, y e = w e) (fun _ _ h => h.2)).trans
  exact hh.trans (by nlinarith)

structure Inputs (I M B : Type) [Fintype I] [Fintype M] [Fintype B]
    [DecidableEq I] [DecidableEq M] [Nonempty M] [Nonempty B]
    (R A₀ G₁ G r p δ ρ : ℝ) (N t k b q : ℕ) : Prop where
  size : Fintype.card (I × M) ≤ N
  Rpos : 0 < R
  Gpos : 0 < G
  slack : 0 ≤ ρ
  thin : ρ < 1
  Rinit : R ≤ Fintype.card M*(1-ρ)
  Ginit : G ≤ Fintype.card B*(1-ρ)
  p0 : 0 < p
  p1 : p ≤ 1
  r0 : 0 < r
  r1 : r ≤ 1
  cost : (Frag.rounds N:ℝ)*2^24 ≤ r*(((R*(1/2))⁻¹ + p)⁻¹ * (1/2))
  finish : (Frag.rounds N:ℝ)*2^24 ≤ r*R
  post : PostTest N r G I M B
  switch : Switch I M B A₀ R G₁ G r b q t
  rows : ∀ S f, Frag.mass (Law.uniform (I → M)).wt
    (Frag.exceptional Frag.pointers (Law.uniform (I → M)).wt f S p A₀ t k) ≤ δ
  cols : ∀ S g, ∃ F, Frag.mass (Law.uniform (I × M → B)).wt F ≤ δ ∧
    ∀ y, S y → ¬ F y → ∀ C : Finset (I × M), C.card ≤ k → Certificate S g G₁ b C y

variable (a : Inputs I M B R A₀ G₁ G r p δ ρ N t k b q)
include a

theorem Inputs.prepare (Rel : (I → B) → A → Prop) (hs : k + q ≤ s) :
    Preparation (liftIndex Rel) (Law.uniform (I → M)).wt (Law.uniform (I × M → B)).wt δ
      (State Rel s t R G) := by
  refine ⟨(Law.uniform _).nn,(Law.uniform _).nn,fun _ _ h =>
    State.safe h a.size a.Rpos a.finish a.r1 a.post,?_⟩
  intro U V f g
  let S x := ¬ U x
  let Z y := ¬ V y
  obtain ⟨F,hF,hcert⟩ := a.cols Z g
  refine ⟨_,F,a.rows S f,hF,?_⟩
  rintro X Y ⟨C,T,z,hc,ht,hst,hbad⟩ hU hV he hf ⟨U',V',hu,hv,hbox⟩
  let P := X.cut (show 0 < Frag.mass X.wt U' from lt_of_lt_of_le (by norm_num) hu)
  let Q := Y.cut (show 0 < Frag.mass Y.wt V' from lt_of_lt_of_le (by norm_num) hv)
  have hx (x) (h : 0 < P.wt x) := Frag.restrict_pos X.nn h
  have hy (y) (h : 0 < Q.wt y) := Frag.restrict_pos Y.nn h
  have hP : RowState (R*(1/2)) C T P := by
    refine ⟨fun x h => hst.row.common x (hx _ h).1,fun x h => hst.row.off x (hx _ h).1,?_⟩
    exact Frag.cap_restrict hst.row.cap a.Rpos (by norm_num : (0:ℝ)<1/2) (by norm_num) hu
  have hQ : Frozen C T z Q := by
    obtain ⟨w,hw⟩ := hst.frozen.fixed
    exact ⟨hst.frozen.sub,⟨w,fun y h => hw y (hy y h).1⟩,
      fun y h => hst.frozen.replies _ (hy y h).1⟩
  have hp := a.post T Q (condition_half hst.pattern hv)
  obtain ⟨x,H,W,X',hpos,hk,hX',hT,hW,hpost,hX⟩ := pick hP ht a.size (S := S) (f := f)
    (A := A₀) (fun x h => ⟨hU x (hx x h).1,he x (hx x h).1⟩)
    a.Rpos a.p0 a.p1 a.r0 a.r1 a.cost hp
  refine index_step hX' hk hs hT hW hQ hpost hc hbad (fun x h => (hX x h).1)
    (fun y h => hcert y (hV y (hy y h).1) (hf y (hy y h).1) H hk) ?_ a.switch
  intro x' y hx' hy'
  exact (hX x' hx').2.trans (hbox x y (hx x hpos).1 (hy y hy').1 (hx x hpos).2 (hy y hy').2)

theorem finite_width (ht : ∀ z, ∃ a, Rel z a)
    (D : DAG (I → M) (I × M → B) A L (liftIndex Rel))
    (hδ : Fintype.card L * δ ≤ ρ) : width ht ≤ k + q := by
  let X := Law.uniform (I → M)
  let Y := Law.uniform (I × M → B)
  by_contra hn
  apply (a.prepare Rel (le_refl _)).no_dag D
  intro U V hu hv
  have hh : 0 < 1-ρ := by linarith [a.thin]
  have hh' : 1-ρ ≤ 1 := sub_le_self _ a.slack
  have hx : 1-ρ ≤ Frag.mass X.wt (fun x => ¬ U x) := by
    rw [Frag.mass_neg,X.total]
    exact sub_le_sub_left (hu.trans hδ) _
  have hy : 1-ρ ≤ Frag.mass Y.wt (fun y => ¬ V y) := by
    rw [Frag.mass_neg,Y.total]
    exact sub_le_sub_left (hv.trans hδ) _
  let P := X.cut (hh.trans_le hx)
  let Q := Y.cut (hh.trans_le hy)
  have hc : Frag.Cap R P.wt Frag.pointers :=
    cap_mono (Frag.cap_restrict Frag.pointer_cap (by positivity) hh hh' hx) a.Rpos a.Rinit
  have hc' : Frag.Cap G Q.wt Frag.pointers :=
    cap_mono (Frag.cap_restrict Frag.pointer_cap (by positivity) hh hh' hy) a.Gpos a.Ginit
  let z : I → B := fun _ => Classical.arbitrary B
  refine ⟨P,Q,⟨∅,∅,z,by simp,by simp,?_,?_⟩,
    fun x h => (Frag.restrict_pos (P := fun x => ¬ U x) (i := x) X.nn h).2,fun y h => (Frag.restrict_pos (P := fun y => ¬ V y) (i := y) Y.nn h).2⟩
  · refine ⟨⟨by simp,by simp,hc.shrink fun _ _ => sdiff_subset⟩,
      ⟨Subset.refl _,⟨fun _ => Classical.arbitrary B,by simp [Fixed]⟩,by simp [answers,Fixed]⟩,?_⟩
    intro C _ w
    simpa only [record_iff,card_record] using Frag.cap_mass hc' (record C w)
  · intro win
    exact hn (width_le ht ⟨z,by simpa [dom] using win⟩)

end Comparison.Lifting
