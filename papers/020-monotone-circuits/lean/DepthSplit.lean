import DepthFirst
/-! Take the heavier branch of a deterministic communication bit. Only
one side pays for a restriction. -/
noncomputable section
namespace Comparison.Depth
open Finset Frag Real
open scoped Classical

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D]
    {P : Law (V → D)} {R A : ℝ} {μ : D → ℝ} {row : D → Finset V}

omit [Fintype V] in
lemma cap_weaken (h : Cap R μ row) (hA : 0 < A) (ha : A ≤ R) : Cap A μ row :=
  ⟨h.nn,fun T => (h.cap T).trans
    (inv_anti₀ (by positivity) (pow_le_pow_left₀ hA.le ha T.card))⟩

omit [Fintype V] [DecidableEq V] in
private theorem half_choice (P : Law D) (f : D → Bool) :
    ∃ b, 1/2 ≤ mass P.wt (fun x => f x = b) := by
  by_cases h : 1/2 ≤ mass P.wt (fun x => f x = true)
  · exact ⟨_,h⟩
  have hh := mass_neg P.wt (fun x => f x = true)
  simp only [P.total,Bool.not_eq_true] at hh
  exact ⟨false,by linarith⟩

lemma half_density {S : (V → D) → Prop} (h : 1/2 ≤ mass P.wt S) (x : V → D) :
    (given P S (lt_of_lt_of_le (by norm_num) h)).wt x ≤ 2 * P.wt x := by
  change Frag.restrict P.wt S x ≤ _
  unfold Frag.restrict
  split
  · rw [div_le_iff₀ (by linarith)]
    linarith [mul_le_mul_of_nonneg_left h (P.nn x)]
  · exact mul_nonneg (by norm_num) (P.nn _)

variable {I M B : Type} [Fintype I] [Fintype M] [Fintype B]
  [DecidableEq I] [DecidableEq M] [Nonempty M] [Nonempty B]
  {C T : Finset (I × M)} {z : I → B} {X : Rows I M}
  {Y : Cols I M B} {G γ : ℝ}

omit [Nonempty M] [Nonempty B] in
lemma slack_double {Q : Cols I M B} (h : Pattern G Y T)
    (hd : ∀ y, Q.wt y ≤ 2 * Y.wt y) : PatternSlack G Q T 2 := by
  intro E he w
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h _ he w) (by norm_num : (0:ℝ) ≤ 2))
  rw [mass,mass,mul_sum]
  refine sum_le_sum ?_
  intro y _
  split <;> first | exact hd _ | simp

theorem Stable.half (h : Stable R G C T z X Y) (hR : 0 < R)
    (hl : γ ≤ 1) (bit : Speaker (I → M) (I × M → B) Bool) :
    ∃ (b : Bool) (X' : Rows I M) (Y' : Cols I M B) (dx dy : ℝ),
      Cost X X' C.card C.card dx ∧ Cost Y Y' T.card T.card dy ∧
      dx + γ*dy ≤ log 2 ∧ RowState (R/2) C T X' ∧ Frozen C T z Y' ∧
      PatternSlack G Y' T 2 ∧ ∀ x y, 0 < X'.wt x → 0 < Y'.wt y → bit.read x y = b := by
  cases bit with
  | alice f =>
    obtain ⟨b,hb⟩ := half_choice X f
    let X' := given X (fun x => f x = b) (lt_of_lt_of_le (by norm_num) hb)
    have hcost : Cost X X' C.card C.card (log 2) := by
      exact cost_of_density (fun x => by rw [exp_log (by norm_num)]; exact half_density hb x) le_rfl
    refine ⟨b,X',Y,log 2,0,hcost,Cost.refl _ _,by simp,
      ⟨fun x hx => h.row.common x (hcost.support _ hx),fun x hx => h.row.off x (hcost.support _ hx),?_⟩,
      h.frozen,slack_double h.pattern (fun y => by linarith [Y.nn y]),?_⟩
    · have hcap := cap_restrict h.row.cap hR (by norm_num : (0:ℝ) < 1/2) (by norm_num) hb
      rw [← div_eq_mul_one_div] at hcap
      exact hcap
    · exact fun _ _ hx _ => (restrict_pos (P:=fun x => f x = b) X.nn hx).2
  | bob g =>
    obtain ⟨b,hb⟩ := half_choice Y g
    let Y' := given Y (fun y => g y = b) (lt_of_lt_of_le (by norm_num) hb)
    have hcost : Cost Y Y' T.card T.card (log 2) := by
      exact cost_of_density (fun y => by rw [exp_log (by norm_num)]; exact half_density hb y) le_rfl
    refine ⟨b,X,Y',0,log 2,Cost.refl _ _,hcost,?_,
      ⟨h.row.common,h.row.off,cap_weaken h.row.cap (by positivity) (by linarith)⟩,
      h.frozen.subLaw hcost.support,slack_double h.pattern (half_density hb),?_⟩
    · rw [zero_add]
      exact mul_le_of_le_one_left (log_nonneg (by norm_num)) hl
    · exact fun _ _ _ hy => (restrict_pos (P:=fun y => g y = b) Y.nn hy).2

theorem Stable.nonneg [DecidableEq B] (h : Stable R G C T z X Y)
    {a b : ℝ} (hx : Bound X C.card a) (hy : Bound Y T.card b) :
    0 ≤ a ∧ 0 ≤ b := by
  obtain ⟨w,hw⟩ := h.frozen.fixed
  exact ⟨hx.nonneg C rfl h.row.common,
    hy.nonneg (record T w) (card_record _ _) (fun y hh => (record_iff _ _ _).mpr (hw y hh))⟩

end Comparison.Depth
