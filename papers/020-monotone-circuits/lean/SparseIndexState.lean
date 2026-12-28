import SparseIndexMass

/-! Maximize the negative of the deficiency potential from Section 5.1
over all admissible rectangles. At a maximizer neither of the two strict
density improvements can occur. -/
noncomputable section
namespace Sparse.Index
open Finset Real
open scoped Classical
variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
  {R c : ℝ} {X A A' : Finset (I → M)} {Y B B' : Finset (I × M → Bool)}
  {T F C G : Finset (I × M)}

structure Valid (X : Finset (I → M)) (Y : Finset (I × M → Bool))
    (A : Finset (I → M)) (B : Finset (I × M → Bool)) (T F : Finset (I × M)) : Prop where
  ax : A ⊆ X
  by' : B ⊆ Y
  neA : A.Nonempty
  neB : B.Nonempty
  ptr : ∀ x ∈ A, Frag.pointers x ∩ T = F
  bit : ∀ y ∈ B, ∀ y' ∈ B, ∀ i ∈ T, y i = y' i

def score (R c : ℝ) (A : Finset (I → M)) (B : Finset (I × M → Bool))
    (T F : Finset (I × M)) :=
  log A.card + F.card*log R + c*(log B.card + T.card*log 2)

def Best (R c : ℝ) (X : Finset (I → M)) (Y : Finset (I × M → Bool))
    (A : Finset (I → M)) (B : Finset (I × M → Bool)) (T F : Finset (I × M)) :=
  ∀ A' B' T' F', Valid X Y A' B' T' F' → score R c A' B' T' F' ≤ score R c A B T F

omit [Fintype M] in
theorem initial (hX : X.Nonempty) (hY : Y.Nonempty) : Valid X Y X Y ∅ ∅ :=
  ⟨Subset.rfl,Subset.rfl,hX,hY,by simp,by simp⟩

theorem best_exists (hX : X.Nonempty) (hY : Y.Nonempty) (R c : ℝ) :
    ∃ A B T F, Valid X Y A B T F ∧ Best R c X Y A B T F := by
  let Ω := Finset (I → M) × Finset (I × M → Bool) × Finset (I × M) × Finset (I × M)
  let S := (univ : Finset Ω).filter (fun j => Valid X Y j.1 j.2.1 j.2.2.1 j.2.2.2)
  have he : S.Nonempty := ⟨(X,Y,∅,∅),mem_filter.mpr ⟨mem_univ _,initial hX hY⟩⟩
  obtain ⟨⟨A,B,T,F⟩,hj,h⟩ := exists_max_image S
    (fun j => score R c j.1 j.2.1 j.2.2.1 j.2.2.2) he
  exact ⟨A,B,T,F,(mem_filter.mp hj).2,fun A' B' T' F' hv =>
    h (A',B',T',F') (mem_filter.mpr ⟨mem_univ _,hv⟩)⟩

omit [Fintype M] in
theorem Valid.subset (v : Valid X Y A B T F) : F ⊆ T := by
  obtain ⟨x,hx⟩ := v.neA
  rw [←v.ptr x hx]
  exact inter_subset_right

omit [Fintype M] in
theorem Valid.step (v : Valid X Y A B T F)
    (ha : A' ⊆ A) (hb : B' ⊆ B) (hna : A'.Nonempty) (hnb : B'.Nonempty)
    (hp : ∀ x ∈ A', Frag.pointers x ∩ C = G)
    (hy : ∀ y ∈ B', ∀ y' ∈ B', ∀ i ∈ C, y i = y' i) :
    Valid X Y A' B' (T ∪ C) (F ∪ G) := by
  refine ⟨ha.trans v.ax,hb.trans v.by',hna,hnb,?_,?_⟩
  · intro x hx
    rw [inter_union_distrib_left,v.ptr x (ha hx),hp x hx]
  · intro y hy' y' hy'' i hi
    rcases mem_union.mp hi with h | h
    · exact v.bit y (hb hy') y' (hb hy'') i h
    · exact hy y hy' y' hy'' i h

omit [Fintype M] in
theorem Best.budget (h : Best R c X Y A B T F) (v : Valid X Y A B T F)
    (hd : Disjoint C T) (hg : G ⊆ C) (h' : Valid X Y A' B' (T ∪ C) (F ∪ G)) :
    log A'.card + G.card*log R + c*(log B'.card + C.card*log 2) ≤ log A.card + c*log B.card := by
  have hh := h _ _ _ _ h'
  have hf := (hd.mono hg v.subset).symm
  unfold score at hh
  rw [card_union_of_disjoint hf,card_union_of_disjoint hd.symm,Nat.cast_add,Nat.cast_add] at hh
  linarith

omit [Fintype M] in
theorem Best.no_pointer (h : Best R c X Y A B T F) (v : Valid X Y A B T F)
    (hR : 0 < R) (hc : 0 ≤ c) (hd : Disjoint C T) (ha : A' ⊆ A)
    (hna : A'.Nonempty) (hp : ∀ x ∈ A', C ⊆ Frag.pointers x) :
    (A'.card:ℝ) / A.card ≤ (R^C.card)⁻¹ := by
  obtain ⟨B',hb,hnb,hsize,hbit⟩ := bit_class B v.neB C
  have h' := v.step ha hb hna hnb (C:=C) (G:=C)
    (fun x hx => inter_eq_right.mpr (hp x hx)) hbit
  have hcost := h.budget v hd Subset.rfl h'
  have hb' := Real.log_le_log (mul_pos (card_pos' v.neB) (by positivity)) hsize
  rw [log_mul (card_pos' v.neB).ne' (by positivity),log_inv,log_pow] at hb'
  have hh : log B.card ≤ log B'.card + C.card*log 2 := by linarith
  apply (Real.log_le_log_iff (div_pos (card_pos' hna) (card_pos' v.neA)) (by positivity)).mp
  rw [log_div (card_pos' hna).ne' (card_pos' v.neA).ne',log_inv,log_pow]
  linarith [mul_le_mul_of_nonneg_left hh hc]

end Sparse.Index
