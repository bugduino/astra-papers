import FiniteShared

namespace Astra.Finite
noncomputable section
open Classical Finset
variable {J I D C P : Type} [Fintype I] [Fintype J] [Fintype D] [Fintype P]
   {T d M : ℕ}

lemma form_ext (p : I → J) (w : V J) (u : V I) :
    form w (extend p u) = form (w ∘ p) u :=
  congrFun (form_extend p w) u

lemma score_add (v x y : V J) : form v (x+y) = form v x + form v y := by
  simp [form,mul_add,sum_add_distrib]

lemma score_scale (v x : V J) (r : ℝ) : form v (r • x) = r * form v x := by
  simp [form,mul_sum,mul_left_comm]

lemma score_draw (v x : V J) (A : D → V J) (b : D → Fin M) :
    form v (draw x A b) = form v x + ∑ j, (b j).val * form v (A j) := by
  simp only [form,draw,mul_add,mul_sum,sum_add_distrib]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma pin_unit {x : V P} (hb : ∀ i, x i = 0 ∨ x i = 1)
    (b : P → Bool) (hn : x ≠ word b) : form x (signs b) + 1 ≤ form (word b) (signs b) := by
  obtain ⟨j,hj⟩ : ∃ j, x j ≠ word b j :=
    by by_contra! h; exact hn (funext h)
  have he : (∑ i : P, if i = j then (1:ℝ) else 0) = 1 := by simp
  unfold form
  rw [← he,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases q : i = j
  · subst i
    rcases hb j with h|h <;> cases t : b j <;> norm_num [word,signs,t,h] at hj ⊢
  · rcases hb i with h|h <;> cases t : b i <;> norm_num [word,signs,t,h,q]

lemma gain {u v : V J} (hu : ∀ j, u j = 0 ∨ u j = 1)
    {ix : I → J} {y : I → Bool} (hv : v ∘ ix = word y)
    (f : V I) (hf : ∀ i, 0 ≤ f i * sign (y i)) :
    form u (extend ix f) ≤ form v (extend ix f) := by
  rw [form_ext,form_ext,hv]
  apply sum_le_sum
  intro i _
  specialize hf i
  rcases hu (ix i) with h|h <;> cases t : y i <;>
    simp [word,sign,t,h] at hf ⊢ <;> linarith

lemma rises {u v : V J} (hu : ∀ j, u j = 0 ∨ u j = 1)
    {ix : I → J} {y : I → Bool} (hv : v ∘ ix = word y)
    (cen : C → V J) (e : Amps T d) (a : Fin d → I) (c : C)
    (w : I → Fin T) (h : form u (cen c) ≤ form v (cen c)) :
    form u (query ix cen e a y c w) ≤ form v (query ix cen e a y c w) := by
  unfold query
  rw [spread_eq,score_add,score_add]
  refine add_le_add ?_ (gain hu hv _ fun i => ?_)
  · unfold before
    rw [score_add,score_add]
    refine add_le_add h ?_
    have f (r : V J) (s : Finset (Fin d)) :
        form r (∑ j ∈ s, shift ix e a (y ∘ a) j) =
          ∑ j ∈ s, amplitude e j * (r (ix (a j)) * sign (y (a j))) := by
      simp only [form,sum_apply,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      simp [shift,axis,mul_ite,mul_left_comm]
    rw [f,f]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_
      (show 0 ≤ amplitude e i by unfold amplitude; positivity)
    have hi : v (ix (a i)) = word y (a i) := congrFun hv (a i)
    rcases hu (ix (a i)) with q|q <;> cases t : y (a i) <;> norm_num [q,hi,word,sign,t]
  · have le : ((w i).val:ℝ) ≤ T := by exact_mod_cast (w i).isLt.le
    cases t : y i <;> simp [sign] <;> linarith [Nat.cast_nonneg (α:=ℝ) (w i).val]

end
end Astra.Finite
