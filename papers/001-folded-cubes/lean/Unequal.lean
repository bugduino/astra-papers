import HintLowerBound

/-!
# Unequal capacities on the folded cube

The vertices are words of k bit pairs. Two vertices are neighbors when they
agree in at most one position. We sum the translates of an information
function and apply the grouped inequality with a common singleton value.
Working with a sum avoids dividing by the singleton value when it is zero.
-/

namespace CubeBound
noncomputable section

open Finset

/-- Add a word by coordinatewise XOR. -/
private def shift : (k : ℕ) → Word Unit k → Word Unit k → Word Unit k
  | 0, _, x => x
  | k+1, t, x => ((t.1.1 ^^ x.1.1, t.1.2 ^^ x.1.2), shift k t.2 x.2)

private theorem shift_comm (k : ℕ) (t x : Word Unit k) :
    shift k t x = shift k x t := by
  induction k with
  | zero => exact Subsingleton.elim (α := Unit) x t
  | succ k ih =>
    rw [shift, shift, Bool.xor_comm t.1.1, Bool.xor_comm t.1.2, ih t.2]

private theorem shift_inv (k : ℕ) (t : Word Unit k) : Function.Involutive (shift k t) := by
  have undo (a b : Bool) : (a ^^ (a ^^ b)) = b := by cases a <;> cases b <;> rfl
  induction k with
  | zero => intro x; rfl
  | succ k ih =>
    intro x
    simp only [shift, undo, ih t.2 x.2, Prod.mk.eta]

private theorem shift_same (k : ℕ) (t x y : Word Unit k) :
    same k (shift k t x) (shift k t y) = same k x y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [shift, same, agrees, Bool.xor_right_inj, ih]

private theorem shift_neighbors (k : ℕ) (t x : Word Unit k) :
    shift k t '' {y | same k x y ≤ 1} = {y | same k (shift k t x) y ≤ 1} := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    change same k (shift k t x) (shift k t z) ≤ 1
    rwa [shift_same]
  · intro hy
    refine ⟨shift k t y, ?_, shift_inv k t y⟩
    change same k x (shift k t y) ≤ 1
    rw [← shift_same k t x (shift k t y), shift_inv k t y]
    exact hy

variable {k : ℕ}

/-- The sum of translates is a normalized, monotone, submodular function. -/
private def allShifts (F : Info (Word Unit k)) : Info (Word Unit k) where
  h := fun S => ∑ t, F.h (shift k t '' S)
  nil := by simp [F.nil]
  mono := by
    intro A B e
    exact sum_le_sum fun _ _ => F.mono (Set.image_mono e)
  dr := by
    intro T A B e
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_le_sum
    intro t _
    rw [Set.image_union, Set.image_union]
    exact F.dr _ (Set.image_mono e)

private theorem shifts_total (F : Info (Word Unit k)) :
    (allShifts F).h Set.univ = (4:ℝ)^k * F.h Set.univ := by
  have h (t : Word Unit k) : shift k t '' Set.univ = Set.univ :=
    Set.image_univ_of_surjective (shift_inv k t).surjective
  simp [allShifts, h, word_count]

private theorem shifts_singleton (F : Info (Word Unit k)) (x : Word Unit k) :
    (allShifts F).h {x} = ∑ t, F.h {t} := by
  change (∑ t, F.h (shift k t '' {x})) = _
  simp_rw [Set.image_singleton, fun t => shift_comm k t x]
  exact Equiv.sum_comp (Function.Involutive.toPerm _ (shift_inv k x)) (fun t => F.h {t})

private theorem shifts_recover (F : Info (Word Unit k))
    (recover : ∀ x, F.c {x} {y | same k x y ≤ 1} = 0) (x : Word Unit k) :
    (allShifts F).c {x} {y | same k x y ≤ 1} = 0 := by
  simp only [Info.c, allShifts, ← sum_sub_distrib]
  apply sum_eq_zero
  intro t _
  rw [Set.image_union, Set.image_singleton, shift_neighbors]
  exact recover _

/-- The grouped bound for a common singleton value c, without rescaling. -/
private theorem common_capacity (F : Info (Word Unit k)) (c : ℝ)
    (cap : ∀ x, F.h {x} = c)
    (recover : ∀ x, F.c {x} {y | same k x y ≤ 1} = 0) :
    2 * F.h Set.univ ≤ ((4:ℝ)^k + 2^k) * c := by
  apply (half_grouped (nodes_half _ k) F (label k)).trans
  rw [add_mul]
  apply add_le_add
  · simp [cap, word_count]
  · have count := exceptional_count Unit k
    rw [Fintype.card_unit, Nat.cast_one, mul_one] at count
    rw [← count, sum_mul]
    apply sum_le_sum
    intro x _
    cases C : label k x with
    | none => simp [cap]
    | some i =>
      simp only [Option.isNone_some, Bool.false_eq_true, if_false, zero_mul]
      refine le_trans (F.reduce _ ?_) (le_of_eq (recover x))
      intro y hy
      cases D : label k y with
      | none => exact Or.inl D
      | some j =>
        exact Or.inr (Set.mem_iUnion.mpr ⟨j,
          Set.mem_iUnion.mpr ⟨map_near k hy C D, D⟩⟩)

/-- The unequal-capacities corollary from Section 3 of Study 001. -/
theorem unequal_capacities (k : ℕ) (F : Info (Word Unit k))
    (recover : ∀ x, F.c {x} {y | same k x y ≤ 1} = 0) :
    2 * F.h Set.univ ≤ (1 + 1 / (2 : ℝ)^k) * ∑ x, F.h {x} := by
  have h := common_capacity (allShifts F) _ (shifts_singleton F) (shifts_recover F recover)
  rw [shifts_total] at h
  apply (mul_le_mul_left (show 0 < (4:ℝ)^k by positivity)).mp
  calc
    _ = 2 * ((4:ℝ)^k * F.h Set.univ) := by ring
    _ ≤ _ := h
    _ = _ := by
      have square : (4:ℝ)^k = ((2:ℝ)^k)^2 := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      rw [square]
      field_simp
      ring

#print axioms CubeBound.unequal_capacities

end
end CubeBound
