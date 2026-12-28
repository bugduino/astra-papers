import DepthPick

/-! Maximizing the projection score off the old fixed cells.
A group is needed only for a set of words of initial mass ≥ 1/2.
Taking the complement of all words with a witness avoids choosing
a particular order of extraction. -/
noncomputable section
namespace Comparison.Depth
open Finset Frag Real
open scoped Classical
variable {I M B : Type} [Fintype I] [Fintype M] [DecidableEq I] [DecidableEq M]
    [Fintype B] [Nonempty B] [DecidableEq B]
    {C T D : Finset (I × M)} {z : I → B} {Y Q : Cols I M B}
    {G G' : ℝ} {N J : ℕ}

def Cheap (T : Finset (I × M)) (Y : Cols I M B) (G : ℝ) : Permit I M B :=
  fun D Q => T ⊆ D ∧
    Cost Y Q T.card D.card (log 2 - (D \ T).card * log (Fintype.card B/G)) ∧
    ∃ w : I × M → B, 1/2 ≤ G^(D \ T).card *
      mass Y.wt (fun y => ∀ e ∈ D \ T, y e = w e)

theorem maximal_size (hn : Fintype.card (I × M) ≤ N)
    (hy : Frozen C T z Y) (hG : 0 < G) :
    1/2 ≤ mass Y.wt (fun y => ∃ t ≤ N, Source C T z G (Cheap T Y G) t y) := by
  by_contra! h
  let R (y : I × M → B) := ¬ ∃ t ≤ N, Source C T z G (Cheap T Y G) t y
  have hh : 1/2 ≤ mass Y.wt R := by
    unfold R
    rw [mass_neg,Y.total]
    linarith
  obtain ⟨w,hw⟩ := hy.fixed
  obtain ⟨H,P,hg,hs,hb⟩ := maximize Y.nn
    (lt_of_lt_of_le (by norm_num) hh) hG (Frag.rest pointers (record T w))
  obtain ⟨y,hpos,hyH⟩ := mass_pos hg.pos
  let U := P.image Prod.fst
  let D := T ∪ U
  have hdis : Disjoint U T := by
    refine disjoint_left.mpr ?_
    intro e he ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    have hu' := mem_sdiff.mp (hg.common _ hyH hu)
    apply hu'.2
    exact mem_image.mpr ⟨u.1,ht,Prod.ext rfl ((hw _ hpos _ ht).symm.trans
      ((pointer_mem _ _).mp hu'.1))⟩
  have hu : D \ T = U := by
    ext e
    simp only [D,mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_left h.2,fun h => ⟨Or.inr h,disjoint_left.mp hdis h⟩⟩
  have he : U.card = P.card := by
    have hm (u) (h : u ∈ P) := (pointer_mem _ u).mp
      (mem_sdiff.mp (hg.common _ hyH h)).1
    exact card_image_iff.mpr fun a ha b hb' he =>
      Prod.ext he ((hm a ha).symm.trans ((congrArg y he).trans (hm b hb')))
  have hed : D.card = T.card + P.card := (card_union_of_disjoint hdis.symm).trans
    (congrArg (T.card + ·) he)
  let Q := given Y H hg.pos
  have hmass := hh.trans hb
  have hcost : Cost Y Q T.card D.card (log 2 - (D \ T).card * log (Fintype.card B/G)) := by
    rw [hed,hu,he]
    simpa [log_div] using restrict_cost hg.pos hG (by norm_num : (0:ℝ) < 1/2) hmass T.card
  have hfixed (u) (hh : H u) : ∀ i ∈ U, u i = y i := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact ((pointer_mem _ _).mp (mem_sdiff.mp (hg.common _ hh hp)).1).trans
      ((pointer_mem _ _).mp (mem_sdiff.mp (hg.common _ hyH hp)).1).symm
  have hf : Fixed Q D y := by
    intro u hu' i hi
    rcases mem_union.mp hi with hi|hi
    · exact (hw u (hcost.support _ hu') _ hi).trans (hw _ hpos _ hi).symm
    exact hfixed u (restrict_pos (P:=H) Y.nn hu').2 _ hi
  apply hs _ hyH
  refine ⟨_,(card_le_univ (D \ T)).trans hn,D,Q,
    ⟨⟨hy.sub.trans subset_union_left,⟨y,hf⟩,(hy.subLaw hcost.support).replies⟩,?_,
    fun u hu' i hi => hf u hu' _ (mem_sdiff.mp hi).1,
    subset_union_left,hcost,y,?_⟩,rfl⟩
  · have hc : Cap G Q.wt (Frag.rest pointers (record T w ∪ P)) := by
      have hh' : Frag.rest pointers (record T w ∪ P) =
          Frag.rest (Frag.rest pointers (record T w)) P := by
        funext u; ext; simp [Frag.rest,not_or,and_assoc]
      rw [hh']; exact hg.cap
    exact cap_pattern hc Q.total (by simp [D,U,image_union,record,image_image,Function.comp_def])
  rw [hu,he]
  exact hmass.trans (mul_le_mul_of_nonneg_left
    (mass_subset Y.nn (fun u _ => hfixed u)) (by positivity))


omit [Nonempty B] [DecidableEq B] in
lemma Cheap.size (h : Cheap T Y G D Q) (hG : 0 < G) (hg : 0 < G')
    (hN : 2 ≤ N) (hs : PatternSlack G' Y T ((N:ℝ)^(6*(J+1)))) :
    ((D \ T).card : ℝ) * log (G'/G) ≤ log 2 + 6*(J+1:ℝ)*log N := by
  obtain ⟨_,_,w,hw⟩ := h
  have hh := hw.trans (mul_le_mul_of_nonneg_left (hs _ sdiff_disjoint w) (by positivity))
  have h : (G'/G)^(D \ T).card ≤ 2*(N:ℝ)^(6*(J+1)) := by
    rw [div_pow,div_le_iff₀ (by positivity)]
    rw [← mul_assoc,← div_eq_mul_inv,le_div_iff₀ (by positivity)] at hh
    linarith
  have h' := log_le_log (by positivity) h
  rw [log_pow,log_mul (by norm_num) (by positivity),log_pow] at h'
  push_cast at h'
  exact h'

omit [Nonempty B] [DecidableEq B] in
lemma Cheap.card (h : Cheap T Y G D Q) :
    D.card = T.card + (D \ T).card := by
  rw [card_sdiff h.1,Nat.add_sub_of_le (card_le_card h.1)]

omit [DecidableEq B] in
lemma Cheap.cost (h : Cheap T Y G D Q) (hg : 0 < G) (hh : G ≤ Fintype.card B) :
    Cost Y Q T.card D.card (log 2) :=
  h.2.1.weaken (sub_le_self _ (mul_nonneg (by positivity)
    (log_nonneg ((one_le_div hg).mpr hh))))

lemma select_size (hn : Fintype.card (I × M) ≤ N) (hy : Frozen C T z Y)
    (hG : 0 < G) :
    ∃ (t₀ : ℕ) (Q : Cols I M B), t₀ ≤ N ∧
      (∀ y, Q.wt y ≤ 2*((N:ℝ)+1) * Y.wt y) ∧
      Inside Q (Source C T z G (Cheap T Y G) t₀) :=
  pick (maximal_size hn hy hG)

end Comparison.Depth
