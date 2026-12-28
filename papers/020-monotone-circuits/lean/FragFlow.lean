import FragQuery

/-! A greedy maximal transport is enough for the query lemma. If its
total is below one, the unsaturated left vertices have capacity more
than one and every neighbor on the right is saturated. -/
noncomputable section
namespace Frag
open Finset
open scoped Classical
variable {X Y : Type} [Fintype X] [Fintype Y]

structure Greedy (l : X → ℝ) (r : Y → ℝ) (S : Finset (X × Y)) (M : X → Y → ℝ) : Prop where
  nn : ∀ x y, 0 ≤ M x y
  sub : ∀ x y, 0 < M x y → (x,y) ∈ S
  rows : ∀ x, ∑ y, M x y ≤ l x
  cols : ∀ y, ∑ x, M x y ≤ r y
  max : ∀ x y, (x,y) ∈ S → (∑ z, M x z) = l x ∨ (∑ z, M z y) = r y

theorem greedy {l : X → ℝ} {r : Y → ℝ} (hl : ∀ x, 0 ≤ l x) (hr : ∀ y, 0 ≤ r y)
    (S : Finset (X × Y)) : ∃ M, Greedy l r S M := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ _ => 0, by constructor <;> simp [hl,hr]⟩
  | @insert a S _ ih =>
    obtain ⟨x,y⟩ := a
    obtain ⟨M,h⟩ := ih
    let d := min (l x - ∑ z, M x z) (r y - ∑ z, M z y)
    have hd : 0 ≤ d := le_min (sub_nonneg.mpr (h.rows _)) (sub_nonneg.mpr (h.cols _))
    let N (i : X) (j : Y) := M i j + if x = i ∧ y = j then d else 0
    have row (i : X) : (∑ j, N i j) = (∑ j, M i j) + if x = i then d else 0 := by
      by_cases hi : x = i <;> simp [N,hi,sum_add_distrib]
    have col (j : Y) : (∑ i, N i j) = (∑ i, M i j) + if y = j then d else 0 := by
      by_cases hj : y = j <;> simp [N,hj,sum_add_distrib]
    have hr' (i : X) : ∑ j, N i j ≤ l i := by
      rw [row]
      by_cases hi : x = i
      · rw [if_pos hi,← hi]
        exact add_le_of_le_sub_left (min_le_left _ _)
      · rw [if_neg hi,add_zero]; exact h.rows i
    have hc' (j : Y) : ∑ i, N i j ≤ r j := by
      rw [col]
      by_cases hj : y = j
      · rw [if_pos hj,← hj]
        exact add_le_of_le_sub_left (min_le_right _ _)
      · rw [if_neg hj,add_zero]; exact h.cols j
    have hn (i : X) (j : Y) : M i j ≤ N i j :=
      le_add_of_nonneg_right (by split; exacts [hd,le_rfl])
    refine ⟨N,fun i j => (h.nn i j).trans (hn i j),?_,hr',hc',?_⟩
    · intro i j hh
      by_cases he : x = i ∧ y = j
      · exact mem_insert.mpr (Or.inl (Prod.ext he.1.symm he.2.symm))
      · exact mem_insert.mpr (Or.inr (h.sub i j (by simpa [N,he] using hh)))
    intro i j hij
    rcases mem_insert.mp hij with hxy|hs
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hxy
      rw [row,col,if_pos rfl,if_pos rfl]
      rcases le_total (l i - ∑ z, M i z) (r j - ∑ z, M z j) with hh|hh
      · left; simp [d,min_eq_left hh]
      · right; simp [d,min_eq_right hh]
    rcases h.max i j hs with hri|hcj
    · exact Or.inl (le_antisymm (hr' _) (hri.symm.le.trans (sum_le_sum fun z _ => hn i z)))
    · exact Or.inr (le_antisymm (hc' _) (hcj.symm.le.trans (sum_le_sum fun z _ => hn z j)))

theorem transport {l : X → ℝ} {r : Y → ℝ} (hl : ∀ x, 0 ≤ l x) (hr : ∀ y, 0 ≤ r y)
    (hl' : ∑ x, l x = 2) (R : X → Y → Prop) :
    (∃ M : X → Y → ℝ, (∀ x y, 0 ≤ M x y) ∧ (∀ x y, 0 < M x y → R x y) ∧
      (∀ x, ∑ y, M x y ≤ l x) ∧ (∀ y, ∑ x, M x y ≤ r y) ∧ (∑ y, ∑ x, M x y) = 1) ∨
    (∃ P, 1 < mass l P ∧ mass r (fun y => ∃ x, P x ∧ R x y) < 1) := by
  let S := univ.filter (fun a : X × Y => R a.1 a.2)
  obtain ⟨M,h⟩ := greedy hl hr S
  let a := ∑ y, ∑ x, M x y
  by_cases ha : 1 ≤ a
  · left
    have hpos := zero_lt_one.trans_le ha
    refine ⟨fun x y => M x y / a, fun x y => div_nonneg (h.nn _ _) hpos.le,?_,?_,?_,?_⟩
    · intro x y hm
      exact (mem_filter.mp (h.sub _ _ ((div_pos_iff_of_pos_right hpos).mp hm))).2
    · intro x
      rw [← sum_div]
      exact (div_le_self (sum_nonneg fun y _ => h.nn x y) ha).trans (h.rows _)
    · intro y
      rw [← sum_div]
      exact (div_le_self (sum_nonneg fun x _ => h.nn x y) ha).trans (h.cols _)
    · simp only [← sum_div]
      exact div_self hpos.ne'
  right
  let P (x : X) := (∑ y, M x y) < l x
  refine ⟨P,?_,?_⟩
  · have hh : mass l (fun x => ¬ P x) ≤ a := by
      unfold a
      rw [sum_comm]
      refine sum_le_sum fun x _ => ?_
      split
      · exact le_of_not_gt (by assumption)
      · exact sum_nonneg fun y _ => h.nn x y
    rw [mass_neg,hl'] at hh
    linarith
  · refine lt_of_le_of_lt (b := a) (sum_le_sum fun y _ => ?_) (lt_of_not_ge ha)
    split
    · rename_i h'
      obtain ⟨x,hx,hxy⟩ := h'
      exact ((h.max x y (mem_filter.mpr ⟨mem_univ _,hxy⟩)).resolve_left
        (ne_of_lt hx)).symm.le
    · exact sum_nonneg fun x _ => h.nn x y

end Frag
