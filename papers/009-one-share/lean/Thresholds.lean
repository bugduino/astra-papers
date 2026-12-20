import Strict

namespace Astra.Share
noncomputable section
open Classical Finset
variable {I : Type} [Fintype I] {F : Finset (V I)} {h f a : Fn I} {μ ν : ℝ}

omit [Fintype I] in
lemma monomial (w : V I) (S : Finset I) {q A} (p : Positive I q A) :
    ∃ B, Positive I q B ∧ A ⊆ B ∧
      (fun X => ∏ i ∈ S, if w i = 1 then X i else 1) ∈ B := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨_,p.const (c:=1) zero_lt_one,Set.subset_insert _ _,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨B,hB,sub,hb⟩ := ih
    simp only [prod_insert hi]
    by_cases hw : w i = 1
    · have r := (hB.var i).mul (Set.mem_insert _ _) (Set.mem_insert_of_mem _ hb)
      refine ⟨_,r,sub.trans ((Set.subset_insert _ _).trans (Set.subset_insert _ _)),?_⟩
      simp only [hw,if_true]
      exact Set.mem_insert _ _
    · exact ⟨B,hB,sub,by simpa [hw] using hb⟩

lemma sum_circuit (F : Finset (V I)) (ne : F.Nonempty) :
    ∃ q B, Positive I q B ∧ partition F ∈ B := by
  induction F using Finset.induction_on with
  | empty => simp at ne
  | @insert w F hw ih =>
    by_cases ht : F.Nonempty
    · obtain ⟨q,A,p,hp⟩ := ih ht
      obtain ⟨B,hB,sub,hb⟩ := monomial w univ p
      have e : partition (insert w F) = weight w + partition F := by
        funext X
        simp [partition,hw]
      rw [e]
      exact ⟨_,_,hB.add (show weight w ∈ B from hb) (sub hp),Set.mem_insert _ _⟩
    · rw [not_nonempty_iff_eq_empty.mp ht]
      obtain ⟨B,hB,_,hb⟩ := monomial w univ Positive.start
      have e : partition (insert w (∅ : Finset _)) = weight w := by
        funext X
        simp [partition]
      rw [e]
      exact ⟨_,B,hB,hb⟩

theorem separation (hb : Binary F) (hs : Supports F h) (pμ : 1 < μ)
    (lt : μ < ν) (size : ν ≤ (F.card : ℝ)) :
    (∃ q B g, Positive I q B ∧ g ∈ B ∧ Works F ν g ∧ ¬ Works F μ g) ↔
      ∃ x, Rich F h μ x ∧ ¬ Rich F h ν x := by
  constructor
  · rintro ⟨q,B,g,p,hg,ok,bad⟩
    obtain ⟨a,ht⟩ := tracked p g hg
    have matchν := on_ties hb hs ht (on_cap hb hs ht (pμ.trans lt) ((works_iff hb hs).mp ok))
    by_contra! same
    have matchμ (x) (hx : Rich F h μ x) := matchν x (same x hx)
    obtain ⟨K,hK,cap⟩ := from_ties hb hs ht matchμ
    exact bad ((works_iff hb hs).mpr ⟨K,hK,fun x hx => cap x hx.ge⟩)
  · rintro ⟨x,hx,miss⟩
    obtain ⟨G,_,ne,ok,bad⟩ := distinguish hb hs pμ size x hx miss
    obtain ⟨q,B,p,ho⟩ := sum_circuit G ne
    exact ⟨q,B,_,p,ho,ok,bad⟩

end
end Astra.Share
