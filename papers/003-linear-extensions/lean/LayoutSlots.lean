import LayoutProgram

/-! Address rows by position, even when two rows have identical
neighbors. Upper vertices come from the distinct name list. -/
namespace Study003.Stacks.Layout
open Fast Stream.Matrix Graph
variable {V : Type} [DecidableEq V]

def cross (r : ℕ) (hit : ℕ → ℕ → Bool) (i j : ℕ) :=
  decide (i < r) && decide (r ≤ j) && hit i (j-r)

def marker (r : ℕ) (test : ℕ → Bool) (i : ℕ) :=
  decide (r ≤ i) && test (i-r)

theorem cross_ok (rs : Rows V) (hit : ℕ → ℕ → Bool)
    (edge : ∀ (i : Fin rs.length) (j : Fin (ids rs).length), hit i.val j.val = decide ((ids rs).get j ∈ rs.get i))
    (i j : Fin (rs.length+(ids rs).length)) :
    cross rs.length hit i.val j.val =
      edgeBit rs (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) := by
  obtain ⟨i,rfl⟩ := (@finSumFinEquiv rs.length (ids rs).length).surjective i
  obtain ⟨j,rfl⟩ := (@finSumFinEquiv rs.length (ids rs).length).surjective j
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      change cross rs.length hit i.val j.val = false
      simp [cross,not_le.mpr j.isLt]
    | inr j =>
      change cross rs.length hit i.val (rs.length+j.val) = _
      simp [cross,i.isLt,edge,edgeBit]
  | inr i =>
    change cross rs.length hit (rs.length+i.val) _ = false
    simp [cross]

theorem marker_ok (rs : Rows V) (x : V) (f : ℕ → Bool)
    (test : ∀ i : Fin (ids rs).length, f i.val = decide ((ids rs).get i = x))
    (i : Fin (rs.length+(ids rs).length)) :
    marker rs.length f i.val = markedBit rs x (finSumFinEquiv.symm i) := by
  obtain ⟨i,rfl⟩ := (@finSumFinEquiv rs.length (ids rs).length).surjective i
  rw [Equiv.symm_apply_apply]
  cases i with
  | inl i =>
    change marker rs.length f i.val = false
    simp [marker,not_le.mpr i.isLt]
  | inr i =>
    change marker rs.length f (rs.length+i.val) = _
    simp [marker,test,markedBit]

theorem data_eq (rs : Rows V) (x y : V) (hit : ℕ → ℕ → Bool) (l r : ℕ → Bool)
    (edge : ∀ (i : Fin rs.length) (j : Fin (ids rs).length), hit i.val j.val = decide ((ids rs).get j ∈ rs.get i))
    (left : ∀ i : Fin (ids rs).length, l i.val = decide ((ids rs).get i = x))
    (right : ∀ i : Fin (ids rs).length, r i.val = decide ((ids rs).get i = y)) :
    contents (rs.length+(ids rs).length) (cross rs.length hit)
      (marker rs.length l) (marker rs.length r) = Stream.Matrix.data rs x y := by
  funext a
  rcases a with ⟨i,j⟩|i|i
  · exact cross_ok rs hit edge i j
  · exact marker_ok rs x l left i
  · exact marker_ok rs y r right i

end Study003.Stacks.Layout
