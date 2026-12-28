import SparseRectangle

/-! Pigeonhole estimates on the two sides of an index rectangle. For
the pointer side the class weights follow the expansion of (1+1/R)^t. -/
noncomputable section
namespace Sparse.Index
open Finset
open scoped Classical
variable {X J V I M : Type} [Fintype X] [DecidableEq X] [DecidableEq J]
  [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
  {R : ℝ} {S : Finset X}

omit [Fintype X] [DecidableEq X] in
theorem card_pos' (h : S.Nonempty) : (0:ℝ) < S.card := by
  exact_mod_cast card_pos.mpr h

def unif (S : Finset X) (h : S.Nonempty) : Comparison.Law X where
  wt x := if x ∈ S then (S.card:ℝ)⁻¹ else 0
  nn x := by split <;> positivity
  total := by simp [←sum_filter, (card_pos' h).ne']

theorem unif_mem (h : S.Nonempty) {x : X} (hx : 0 < (unif S h).wt x) : x ∈ S := by
  by_contra hn
  simp [unif,hn] at hx

theorem unif_mass (h : S.Nonempty) (A : X → Prop) [DecidablePred A] :
    Frag.mass (unif S h).wt A = (S.filter A).card / (S.card:ℝ) := by
  rw [div_eq_mul_inv]
  trans ∑ x ∈ S, if A x then (S.card:ℝ)⁻¹ else 0
  · have hs : univ.filter (· ∈ S) = S := by ext; simp
    have he (f : X → ℝ) : ∑ x ∈ S, f x = ∑ x, if x ∈ S then f x else 0 := by rw [←sum_filter,hs]
    rw [he]
    refine sum_congr rfl fun x _ => ?_
    by_cases hA : A x <;> simp [hA,unif]
  · rw [←sum_filter,sum_const,nsmul_eq_mul]

omit [Fintype X] [DecidableEq X] in
theorem weighted (h : S.Nonempty) (J' : Finset J) (f : X → J) (hf : ∀ x ∈ S, f x ∈ J')
    (w : J → ℝ) (hw : ∀ j ∈ J', 0 < w j) (ht : ∑ j ∈ J', w j = 1) :
    ∃ j ∈ J', (S.filter (fun x => f x = j)).Nonempty ∧
      (S.card:ℝ)*w j ≤ (S.filter (fun x => f x = j)).card := by
  have he : (∑ j ∈ J', ((S.filter (fun x => f x = j)).card:ℝ)) = S.card := by
    have hh (j) : ((S.filter (fun x => f x = j)).card:ℝ) =
        ∑ x ∈ S, if f x = j then (1:ℝ) else 0 := by simp [←sum_filter]
    simp_rw [hh]
    rw [sum_comm]
    simp [filter_eq_self.mpr hf]
  obtain ⟨x,hx⟩ := h
  classical
  by_contra! hfail
  have hs : (∑ j ∈ J', ((S.filter (fun x => f x = j)).card:ℝ)) <
      ∑ j ∈ J', (S.card:ℝ)*w j := by
    have hh (j) (hj : j ∈ J') : ((S.filter (fun x => f x = j)).card:ℝ) < (S.card:ℝ)*w j := by
      by_cases he : (S.filter (fun x => f x = j)).Nonempty
      · exact hfail j hj he
      rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero]
      exact mul_pos (card_pos' ⟨x,hx⟩) (hw _ hj)
    exact sum_lt_sum_of_nonempty (show J'.Nonempty from ⟨_,hf x hx⟩) hh
  rw [he,←mul_sum,ht,mul_one] at hs
  exact lt_irrefl _ hs

omit [Fintype V] in
theorem bit_class (B : Finset (V → Bool)) (h : B.Nonempty) (C : Finset V) :
    ∃ B' ⊆ B, B'.Nonempty ∧ (B.card:ℝ)*(2^C.card)⁻¹ ≤ B'.card ∧
      ∀ y ∈ B', ∀ y' ∈ B', ∀ i ∈ C, y i = y' i := by
  let f (y : V → Bool) (i : ↥C) := y i
  obtain ⟨j,_,hj,hw⟩ := weighted h univ f (fun _ _ => mem_univ _)
    (fun _ => ((2:ℝ)^C.card)⁻¹) (by intros; positivity)
    (by simp [Fintype.card_fun])
  refine ⟨_,filter_subset _ _,hj,hw,?_⟩
  intro y hy y' hy' i hi
  exact congrFun ((mem_filter.mp hy).2.trans (mem_filter.mp hy').2.symm) ⟨i,hi⟩

omit [Fintype M] in
theorem pointer_class (A : Finset (I → M)) (h : A.Nonempty) (C : Finset (I × M)) (hR : 0 < R) :
    ∃ F ⊆ C, ∃ A' ⊆ A, A'.Nonempty ∧
      (A.card:ℝ)*((R^F.card)⁻¹ / (1+1/R)^C.card) ≤ A'.card ∧
      ∀ x ∈ A', Frag.pointers x ∩ C = F := by
  let f (x : I → M) := Frag.pointers x ∩ C
  have he : (∑ F ∈ C.powerset, (R^F.card)⁻¹ / (1+1/R)^C.card) = 1 := by
    have hh : (∑ F ∈ C.powerset, (R^F.card)⁻¹) = (1+1/R)^C.card := by
      simpa only [one_pow,mul_one,one_div,inv_pow,add_comm (R⁻¹)] using Frag.binom C (1/R) 1
    rw [←sum_div,hh,div_self (by positivity)]
  obtain ⟨F,hF,hA,hw⟩ := weighted h C.powerset f
    (fun _ _ => mem_powerset.mpr inter_subset_right)
    (fun F => (R^F.card)⁻¹ / (1+1/R)^C.card) (by intros; positivity) he
  exact ⟨F,mem_powerset.mp hF,_,filter_subset _ _,hA,hw,fun _ hx => (mem_filter.mp hx).2⟩

end Sparse.Index
