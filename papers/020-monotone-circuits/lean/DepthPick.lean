import DepthSeed

/-! Selection by exact size, and the zero-query case. -/
noncomputable section
namespace Comparison.Depth
open Finset Frag Real
open scoped Classical
variable {I M B : Type} [Fintype I] [Fintype M] [DecidableEq I] [DecidableEq M]
    [Nonempty M] [Fintype B] [Nonempty B] [DecidableEq B]
    {C T D : Finset (I × M)} {z : I → B} {X : Rows I M} {Y : Cols I M B}
    {R A G G' γ : ℝ} {N t₀ : ℕ} {ok : Permit I M B}

omit [Nonempty M] [Nonempty B] [DecidableEq B] in
theorem pick (h : 1/2 ≤ mass Y.wt (fun y => ∃ t ≤ N, Source C T z G ok t y)) :
    ∃ (t₀ : ℕ) (Q : Cols I M B), t₀ ≤ N ∧
      (∀ y, Q.wt y ≤ 2*((N:ℝ)+1) * Y.wt y) ∧ Inside Q (Source C T z G ok t₀) := by
  let f (t : ℕ) := mass Y.wt (Source C T z G ok t)
  have hh : 1/2 ≤ ∑ t ∈ range (N+1), f t := h.trans
    (mass_cover Y.nn _ (Source C T z G ok) (by
      rintro y _ ⟨t,ht,hy⟩
      exact ⟨t,mem_range.mpr (by omega),hy⟩))
  obtain ⟨t,ht,hmax⟩ := (range (N+1)).exists_max_image f ⟨0,by simp⟩
  have he := hh.trans (sum_le_sum hmax)
  rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one] at he
  have hp : 0 < f t := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) he) (by positivity)
  refine ⟨t,given Y _ hp,Nat.le_of_lt_succ (mem_range.mp ht),?_,?_⟩
  · intro y
    change Frag.restrict Y.wt _ _ ≤ _
    unfold Frag.restrict
    split
    · rw [div_le_iff₀ hp]
      linarith only [mul_le_mul_of_nonneg_right he (Y.nn y)]
    exact mul_nonneg (by positivity) (Y.nn y)
  exact fun y hy => (restrict_pos (P:=Source C T z G ok t) Y.nn hy).2

omit [Nonempty M] [Nonempty B] [DecidableEq B] in
lemma pattern_weaken (hp : Pattern G Y D) (hG : 0 < G') (hg : G' ≤ G) :
    Pattern G' Y D := by
  intro F hf w
  exact (hp _ hf _).trans (inv_anti₀ (by positivity) (pow_le_pow_left₀ hG.le hg _))

omit [Nonempty B] [DecidableEq B] in
theorem small_case (hx : RowState R C T X)
    (hy : Frozen C D z Y) (hp : Pattern G Y D)
    (hR : 0 < R) (hA : 0 < A) (ha : A ≤ R*(1-γ))
    (hG : 0 < G') (hg : G' ≤ G) (hg₀ : 0 ≤ γ) (hg₁ : γ < 1)
    (hd : ((D \ T).card : ℝ)/R ≤ γ) :
    ∃ X' : Rows I M, Stable A G' C D z X' Y ∧
      Cost X X' C.card C.card (-log (1-γ)) := by
  let H := fun x => Disjoint (free C x) (D \ T)
  have h : 1-γ ≤ mass X.wt H :=
    (sub_le_sub_left hd 1).trans (avoid_many hx.cap X.total _)
  have hpos := (sub_pos.mpr hg₁).trans_le h
  have hc : Cost X (given X H hpos) C.card C.card (-log (1-γ)) := by
    refine cost_of_density ?_ le_rfl
    intro x
    rw [exp_neg,exp_log (sub_pos.mpr hg₁)]
    change Frag.restrict X.wt H x ≤ _
    unfold Frag.restrict
    split
    · rw [inv_mul_eq_div]
      exact div_le_div_of_nonneg_left (X.nn _) (sub_pos.mpr hg₁) h
    exact mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hg₁.le)) (X.nn x)
  refine ⟨_,⟨⟨fun x hh => hx.common _ (hc.support _ hh),?_,
    cap_weaken (cap_restrict hx.cap hR (sub_pos.mpr hg₁) (by linarith) h) hA ha⟩,
    hy,pattern_weaken hp hG hg⟩,hc⟩
  intro x hh
  have hh' : H x := (restrict_pos (P:=H) X.nn hh).2
  exact disjoint_left.mpr fun i hi hd' => disjoint_left.mp hh' hi
    (mem_sdiff.mpr ⟨hd',disjoint_left.mp (hx.off _ (hc.support _ hh)) hi⟩)

end Comparison.Depth
