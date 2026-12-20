import Prices

namespace Astra.Share
noncomputable section
open Classical Finset Real
variable {I : Type} [Fintype I] {F : Finset (V I)} {h : Fn I} {μ ν : ℝ}

lemma direct (hb : Binary F) (hs : Supports F h) : Tracks (partition F) h := by
  have ha : Approximates F 1 (partition F) := by
    refine ⟨le_rfl,?_⟩
    simp
  refine ⟨fun x => (exp_pos _).trans_le (sandwich hb hs x).1,
    ⟨max (log 1) (log (1 * (F.card : ℝ))),fun x => ?_⟩,fun _ _ ht => top_scale hs _ ht,top_stable hs⟩
  rw [abs_sub_comm]
  exact ha.log_close hb hs x

/-- Which exact promises distinguish circuits? Deleting a proper set of
winners witnesses the change whenever the tie count crosses a threshold. -/
theorem distinguish (hb : Binary F) (hs : Supports F h) (pμ : 1 < μ)
    (size : ν ≤ (F.card : ℝ)) (x : V I)
    (hit : Rich F h μ x) (miss : ¬ Rich F h ν x) :
    ∃ G : Finset (V I), G ⊆ F ∧ G.Nonempty ∧
      Works F ν (partition G) ∧ ¬ Works F μ (partition G) := by
  let S := F.filter fun v => form v x = h x
  have small : (S.card : ℝ) < ν := lt_of_not_ge miss
  let G := F \ S
  have sub : G ⊆ F := sdiff_subset
  have out (T : Finset (V I)) (ht : T ⊆ F) (many : ν ≤ (T.card : ℝ)) :
      ∃ v ∈ T, v ∈ G := by
    have ns : ¬ T ⊆ S := by
      intro inc
      have le : (T.card : ℝ) ≤ S.card := by exact_mod_cast card_le_card inc
      exact not_le_of_gt (small.trans_le many) le
    obtain ⟨v,hv,hs'⟩ := not_subset.mp ns
    exact ⟨v,hv,mem_sdiff.mpr ⟨ht hv,hs'⟩⟩
  obtain ⟨w,_,hw⟩ := out F (fun _ hw => hw) size
  have ne : G.Nonempty := ⟨_,hw⟩
  obtain ⟨a,ha⟩ := optimum_exists ne
  have tr := direct (fun v hv => hb v (sub hv)) ha
  refine ⟨G,sub,ne,(works_iff hb hs).mpr ?_,fun ok => ?_⟩
  · have eq (z) (hz : Rich F h ν z) : a z = h z := by
      obtain ⟨v,hv,hv'⟩ := out _ (filter_subset _ F) hz
      have e := (mem_filter.mp hv).2
      exact (top_at ha _ hv' fun u hu => ((hs z).1 u (sub hu)).trans_eq e.symm).trans e
    obtain ⟨K,hK,ok⟩ := from_ties hb hs tr eq
    exact ⟨K,hK,fun z hz => ok z hz.ge⟩
  · have eq := on_ties hb hs tr (on_cap hb hs tr pμ ((works_iff hb hs).mp ok)) x hit
    obtain ⟨_,y,hy,e⟩ := ha x
    exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨sub hy,e.trans eq⟩)

end
end Astra.Share
