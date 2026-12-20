import Tilt

namespace Astra.Share
noncomputable section
open Classical Finset Real
variable {I : Type} [Fintype I] {F : Finset (V I)} {h : Fn I} {μ : ℝ}

omit [Fintype I] in
lemma cutoff (F : Finset (V I)) (μ : ℝ) :
    ∃ B : ℝ, ∀ S ∈ F.powerset, (S.card:ℝ) < μ →
      (S.card:ℝ) + F.card * exp (-B) < μ := by
  refine uniform F.powerset
    (fun S B => (S.card:ℝ) < μ → (S.card:ℝ) + F.card * exp (-B) < μ) ?_ ?_
  · intro S a b hab ha hs
    exact lt_of_le_of_lt (by gcongr) (ha hs)
  intro S _
  by_cases hs : (S.card:ℝ) < μ
  · let r := (μ-S.card)/(F.card+1:ℝ)
    have hr : 0 < r := div_pos (by linarith) (by positivity)
    have he : r * (F.card+1:ℝ) = μ-S.card := div_mul_cancel₀ _ (by positivity)
    refine ⟨-log r,fun _ => ?_⟩
    rw [neg_neg,exp_log hr]
    linarith
  exact ⟨0,fun h => False.elim (hs h)⟩

lemma near (hb : Binary F) (hs : Supports F h) (μ : ℝ) :
    ∃ B : ℝ, ∀ x, μ ≤ mass F h x →
      μ ≤ ((F.filter (fun a => h x - form a x ≤ B)).card:ℝ) := by
  obtain ⟨B,hB⟩ := cutoff F μ
  refine ⟨B,fun x hx => ?_⟩
  let S := F.filter fun a => h x - form a x ≤ B
  by_contra! hsmall
  have ht := hB S (mem_powerset.mpr (filter_subset _ _)) hsmall
  apply not_le.mpr ht
  rw [mass_eq hb] at hx
  refine hx.trans ?_
  calc
    _ ≤ ∑ a ∈ F, ((if h x - form a x ≤ B then 1 else 0) + exp (-B)) := by
      apply sum_le_sum
      intro a ha
      split
      · exact (exp_le_one_iff.mpr (sub_nonpos.mpr ((hs x).1 a ha))).trans
          (le_add_of_nonneg_right (exp_pos _).le)
      · rename_i h
        rw [zero_add,exp_le_exp]
        linarith
    _ = _ := by simp [S,sum_add_distrib,← sum_filter]

lemma near_ties (hb : Binary F) (hs : Supports F h) (μ : ℝ) :
    ∃ C : ℝ, ∀ x, μ ≤ mass F h x → ∃ z, Small z C ∧ Rich F h μ (x-z) := by
  obtain ⟨B,hB⟩ := near hb hs μ
  let rows (y : V I) := F.image (fun a => y-a)
  have hc : ∀ y, ∃ C, ∀ S ∈ (rows y).powerset, Restores (rows y) S B C := by
    intro y
    exact uniform (rows y).powerset (fun S C => Restores (rows y) S B C)
      (fun _ _ _ l => restore_mono l) (fun S h => restore _ _ (mem_powerset.mp h) B)
  obtain ⟨C,hC⟩ := uniform F (fun y C => ∀ S ∈ (rows y).powerset, Restores (rows y) S B C)
    (fun _ _ _ l hy S hS => restore_mono l (hy S hS)) (fun y _ => hc y)
  refine ⟨C,fun x hx => ?_⟩
  obtain ⟨h0,y,hy,he⟩ := hs x
  let S := (rows y).filter (fun a => form a x ≤ B)
  have hn : ∀ a ∈ rows y, 0 ≤ form a x := by
    intro a ha
    obtain ⟨b,hb',rfl⟩ := mem_image.mp ha
    rw [subf,he]
    exact sub_nonneg.mpr (h0 b hb')
  obtain ⟨z,hz,hf,ht⟩ := hC y hy S (mem_powerset.mpr (filter_subset _ _)) x hn
    (fun _ ha => (mem_filter.mp ha).2)
  have hw : h (x-z) = form y (x-z) := by
    apply top_at hs _ hy
    intro b hb'
    have hh := hf (y-b) (mem_image_of_mem (fun a => y-a) hb')
    rw [subf] at hh
    exact sub_nonneg.mp hh
  refine ⟨z,hz,(hB x hx).trans (Nat.cast_le.mpr (card_le_card ?_))⟩
  intro b hb'
  obtain ⟨hm,hc'⟩ := mem_filter.mp hb'
  have eq := ht (y-b) (mem_filter.mpr ⟨mem_image_of_mem (fun a => y-a) hm,by
    rw [subf,he]; exact hc'⟩)
  rw [subf] at eq
  exact mem_filter.mpr ⟨hm,(sub_eq_zero.mp eq).symm.trans hw.symm⟩

end
end Astra.Share
