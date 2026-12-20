import FiniteBounds

/-! A bounded correction to a direction with specified co-winners.
The argument uses only finite systems of real linear forms. -/
namespace Astra.Share
noncomputable section
open Classical Finset Real
variable {I : Type} [Fintype I]

def Small (x : V I) (C : ℝ) := ∀ i, |x i| ≤ C

lemma form_small (a : V I) {x : V I} {C : ℝ} (h : Small x C) :
    |form a x| ≤ (∑ i, |a i|) * C := by
  rw [form,sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _))

lemma small_bound (x : V I) : Small x (∑ i, |x i|) :=
  fun i => single_le_sum (f:=fun i => |x i|) (fun _ _ => abs_nonneg _) (mem_univ i)

lemma fsub (a x y : V I) : form a (x-y) = form a x - form a y := by
  simp [form,mul_sub,sum_sub_distrib]

lemma subf (a b x : V I) : form (a-b) x = form a x - form b x := by
  simp [form,sub_mul,sum_sub_distrib]

lemma uniform {ι : Type} (s : Finset ι) (P : ι → ℝ → Prop)
    (mono : ∀ i a b, a ≤ b → P i a → P i b)
    (h : ∀ i ∈ s, ∃ a : ℝ, P i a) :
    ∃ b : ℝ, ∀ i ∈ s, P i b := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨a,ha⟩ := h i (mem_insert_self _ _)
    obtain ⟨b,hb⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    exact ⟨max a b,(forall_mem_insert _ _ _).mpr ⟨mono i _ _ (le_max_left _ _) ha,
      fun j hj => mono j _ _ (le_max_right _ _) (hb j hj)⟩⟩

/-- Bounded evaluations have a bounded simultaneous representative. -/
theorem lift_rows (S : Finset (V I)) (B : ℝ) :
    ∃ C : ℝ, ∀ x : V I, (∀ a ∈ S, |form a x| ≤ B) →
      ∃ z, Small z C ∧ ∀ a ∈ S, form a z = form a x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,fun _ _ => ⟨0,by simp [Small],by simp⟩⟩
  | @insert a S _ ih =>
    obtain ⟨C,hC⟩ := ih
    by_cases h : ∃ v, (∀ b ∈ S, form b v = 0) ∧ form a v ≠ 0
    · obtain ⟨v,hv,ha⟩ := h
      let K := (B + (∑ i, |a i|)*C) / |form a v|
      refine ⟨C + K * (∑ i, |v i|),fun x hx => ?_⟩
      obtain ⟨z,hz,he⟩ := hC x (fun b hb => hx b (mem_insert_of_mem hb))
      let t := (form a x - form a z) / form a v
      have ht : |t| ≤ K := by
        unfold t K
        rw [abs_div]
        exact div_le_div_of_nonneg_right ((abs_sub _ _).trans
          (add_le_add (hx a (mem_insert_self _ _)) (form_small a hz))) (abs_nonneg _)
      refine ⟨z+t • v,?_,?_⟩
      · intro i
        rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        apply (abs_add_le _ _).trans
        rw [abs_mul]
        exact add_le_add (hz i) (mul_le_mul ht (small_bound v i) (abs_nonneg _)
          ((abs_nonneg _).trans ht))
      · rw [forall_mem_insert]
        constructor
        · rw [form_add,form_smul,show t * form a v = _ from div_mul_cancel₀ _ ha]
          ring
        · intro b hb
          rw [form_add,form_smul,hv b hb,he b hb,mul_zero,add_zero]
    · refine ⟨C,fun x hx => ?_⟩
      obtain ⟨z,hz,he⟩ := hC x (fun b hb => hx b (mem_insert_of_mem hb))
      refine ⟨z,hz,?_⟩
      rw [forall_mem_insert]
      refine ⟨?_,he⟩
      by_contra hn
      have hnz : form a (z-x) ≠ 0 := by rw [fsub]; exact sub_ne_zero.mpr hn
      exact h ⟨z-x,fun b hb => by rw [fsub,he b hb,sub_self],hnz⟩

def Restores (F S : Finset (V I)) (B C : ℝ) :=
  ∀ x : V I, (∀ a ∈ F, 0 ≤ form a x) → (∀ a ∈ S, form a x ≤ B) →
    ∃ z, Small z C ∧ (∀ a ∈ F, 0 ≤ form a (x-z)) ∧ ∀ a ∈ S, form a (x-z) = 0

lemma restore_mono {F S : Finset (V I)} {B C D : ℝ} (h : C ≤ D) (p : Restores F S B C) :
    Restores F S B D := by
  intro x hx hs
  obtain ⟨z,hz,hf,he⟩ := p x hx hs
  exact ⟨z,fun i => (hz i).trans h,hf,he⟩

/-- If an unselected inequality breaks, its value was bounded too.
Add it to the selected set and restart at the original point. -/
lemma restore (F S : Finset (V I)) (sub : S ⊆ F) (B : ℝ) :
    ∃ C, Restores F S B C := by
  obtain ⟨C,hC⟩ := lift_rows S B
  let extra (a : V I) := max B ((∑ i, |a i|)*C)
  have more : ∀ a ∈ F \ S, ∃ D, Restores F (insert a S) (extra a) D := by
    intro a ha
    obtain ⟨hf,hs⟩ := mem_sdiff.mp ha
    exact restore F _ (insert_subset hf sub) (extra a)
  obtain ⟨D,hD⟩ := uniform (F \ S) (fun a D => Restores F (insert a S) (extra a) D)
    (fun _ _ _ h => restore_mono h) more
  refine ⟨max C D,fun x hx hs => ?_⟩
  obtain ⟨z,hz,he⟩ := hC x (fun a ha => by rw [abs_of_nonneg (hx a (sub ha))]; exact hs a ha)
  have hzero (a) (ha : a ∈ S) : form a (x-z) = 0 := by rw [fsub,he a ha,sub_self]
  by_cases ok : ∀ a ∈ F, 0 ≤ form a (x-z)
  · exact ⟨z,fun i => (hz i).trans (le_max_left _ _),ok,hzero⟩
  push_neg at ok
  obtain ⟨a,ha,han⟩ := ok
  have hn : a ∉ S := fun h => (hzero a h).not_lt han
  have hax : form a x ≤ extra a := by
    rw [fsub] at han
    exact (sub_neg.mp han).le.trans ((le_abs_self _).trans ((form_small a hz).trans (le_max_right _ _)))
  obtain ⟨w,hw,hf,ht⟩ := hD a (mem_sdiff.mpr ⟨ha,hn⟩) x hx
    ((forall_mem_insert _ _ _).mpr ⟨hax,fun b hb => (hs b hb).trans (le_max_left _ _)⟩)
  exact ⟨w,fun i => (hw i).trans (le_max_right _ _),hf,fun b hb => ht b (mem_insert_of_mem hb)⟩
termination_by F.card - S.card
decreasing_by
  have hh := card_le_card (insert_subset hf sub)
  rw [card_insert_of_not_mem hs] at hh ⊢
  omega

end
end Astra.Share
