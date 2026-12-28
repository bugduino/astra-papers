import DepthRoute
import FragQuery

/-! Common invariant for decision depth and the width game. Cells
outside the active universe are ignored in the mask tests. -/
noncomputable section
namespace Comparison.Depth
open Finset Frag
open scoped Classical

variable {I M B A : Type} [Fintype I] [Fintype M] [Fintype B]
  [DecidableEq I] [DecidableEq M] [DecidableEq B]

abbrev Rows (I M : Type) [Fintype I] [DecidableEq I] [Fintype M] :=
  Law (I → M)

abbrev Cols (I M B : Type) [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    [Fintype B] := Law (I × M → B)

def dom (C : Finset (I × M)) := C.image Prod.fst

def free (C : Finset (I × M)) := Frag.rest pointers C

def answers (C : Finset (I × M)) (z : I → B) (Y : Cols I M B) :=
  Fixed Y C (fun e => z e.1)

structure RowState (R : ℝ) (C T : Finset (I × M)) (X : Rows I M) : Prop where
  common : ∀ x, 0 < X.wt x → C ⊆ pointers x
  off : ∀ x, 0 < X.wt x → Disjoint (free C x) T
  cap : Cap R X.wt (free C)

structure Frozen (C T : Finset (I × M)) (z : I → B) (Y : Cols I M B) : Prop where
  sub : C ⊆ T
  fixed : ∃ w, Fixed Y T w
  replies : answers C z Y

structure Stable (R G : ℝ) (C T : Finset (I × M)) (z : I → B)
    (X : Rows I M) (Y : Cols I M B) : Prop where
  row : RowState R C T X
  frozen : Frozen C T z Y
  pattern : Pattern G Y T

def SubLaw {X : Type} [Fintype X] (P Q : Law X) :=
  ∀ x, 0 < P.wt x → 0 < Q.wt x

variable {C T : Finset (I × M)} {z : I → B} {X : Rows I M}
  {Y : Cols I M B} {R G r : ℝ} {N : ℕ}

theorem RowState.card (h : RowState R C T X) : (dom C).card = C.card := by
  obtain ⟨x,hx⟩ := X.some_atom
  have hc := h.common x hx
  exact card_image_iff.mpr fun p hp q hq he => Prod.ext he
    (((pointer_mem x p).mp (hc hp)).symm.trans
      ((congrArg x he).trans ((pointer_mem x q).mp (hc hq))))

theorem RowState.cells {x : I → M} (h : RowState R C T X) (hx : 0 < X.wt x)
    (i : I) (hi : i ∈ dom C) : (i,x i) ∈ C := by
  obtain ⟨⟨j,m⟩,hp,rfl⟩ := mem_image.mp hi
  change (j,x j) ∈ C
  have he : x j = m := (pointer_mem x (j,m)).mp (h.common _ hx hp)
  rwa [he]

/-- Mask test needed for the local postconditioning. The slack of 2
permits conditioning on a half of the column law. -/
def PatternSlack (G : ℝ) (Y : Cols I M B) (T : Finset (I × M)) (b : ℝ) :=
  ∀ E, Disjoint E T → ∀ w : I × M → B,
    mass Y.wt (fun y => ∀ e ∈ E, y e = w e) ≤ b * (G^E.card)⁻¹

def PostTest (N : ℕ) (r G : ℝ) (I M B : Type)
    [Fintype I] [Fintype M] [Fintype B] [DecidableEq I] [DecidableEq M] :=
  ∀ (T : Finset (I × M)) (Y : Cols I M B), PatternSlack G Y T 2 →
    fail r (Post N r Y T) ≤ 1/4

omit [DecidableEq B] in
theorem Stable.completion (h : Stable R G C T z X Y)
    (hn : Fintype.card (I × M) ≤ N) (hR : 0 < R)
    (hr : (rounds N : ℝ)*2^24 ≤ r*R) (hr1 : r ≤ 1)
    (hp : PostTest N r G I M B) (w : I → B) (hw : Agrees (dom C) z w) :
    ∃ x y, 0 < X.wt x ∧ 0 < Y.wt y ∧ ∀ i, y (i,x i) = w i := by
  have hr0 : 0 < r := pos_of_mul_pos_left (lt_of_lt_of_le
    (by unfold rounds; positivity) hr) hR.le
  have hsl : PatternSlack G Y T 2 := by
    intro E hd a
    have hh := h.pattern E hd a
    exact hh.trans (le_mul_of_one_le_left ((mass_nn Y.nn _).trans hh) (by norm_num))
  have hhit := hit h.row.cap X.total (fun x _ => (card_le_univ _).trans hn) hR hr hr1
  have hex : ∃ W, Hit (free C) X.wt W ∧ Post N r Y T W := by
    by_contra! hbad
    have he := hp _ _ hsl
    rw [fail_mass] at hhit he
    have hh : mass (ber r) (fun W => Hit (free C) X.wt W) ≤ 1/4 :=
      (mass_subset (ber_nn hr0.le hr1) (fun W _ hh => hbad W hh)).trans he
    rw [mass_neg _ (Hit _ _),ber_sum] at hhit
    linarith
  obtain ⟨W,⟨x,hx,hsub⟩,hpost⟩ := hex
  obtain ⟨Q,hfixed,hdom,_⟩ := hpost (free C x) hsub (h.row.off x hx) (fun e => w e.1)
  obtain ⟨y,hy⟩ := Q.some_atom
  have hy' := pos_of_mul_pos_right (hy.trans_le (hdom _)) (by positivity)
  refine ⟨x,y,hx,hy',?_⟩
  intro i
  by_cases hc : (i,x i) ∈ C
  · exact (h.frozen.replies _ hy' _ hc).trans (hw _ (mem_image_of_mem Prod.fst hc))
  · exact hfixed _ hy _ (mem_sdiff.mpr ⟨(pointer_mem x _).mpr rfl,hc⟩)

/-- Interface of the change-of-law restoration. q counts *all* extra
queries and Bmax includes the original C. The bound b on each
certificate includes C, matching Comparison.Certificate. -/
def Switch (I M B : Type) [Fintype I] [Fintype M] [Fintype B]
    [DecidableEq I] [DecidableEq M] (A₀ R G₁ G r : ℝ) (b q Bmax : ℕ) :=
  ∀ (C T : Finset (I × M)) (z : I → B) (X : Rows I M) (Q : Cols I M B)
    (S : (I × M → B) → Prop) (g : (I × M → B) → ℝ),
    RowState A₀ C T X → answers C z Q → Mask r Q (T ∪ C) →
    Inside Q (Certificate S g G₁ b C) →
    Route (fun p w n => n ≤ q ∧ p.card ≤ C.card + n ∧
      ∃ (C' T' : Finset (I × M)) (X' : Rows I M) (Y' : Cols I M B),
        C ⊆ C' ∧ dom C' ⊆ p ∧ Agrees (dom C) z w ∧ T'.card ≤ Bmax ∧
        SubLaw X' X ∧ Stable R G C' T' w X' Y' ∧
        ∃ y, 0 < Q.wt y ∧ Inside Y' (fun y' => S y' ∧ g y ≤ g y'))
      (dom C) z 0

end Comparison.Depth
