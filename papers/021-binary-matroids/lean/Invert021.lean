import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
Invertibility of a family of sparse binary linear maps.

We add one block at a time. From an injective partial map, any collision
after one more block produces a vector sent to the new direction by the
old map. Injectivity makes this vector unique. A translation therefore
pairs every bad choice for the new block with a good choice.
-/

open Finset
open scoped Classical

namespace Invert021

variable {E B : Type*} [Fintype B]

/-- The linear map with the rank-one contributions of the blocks in `s`. -/
def partialMap (test : E × B → E → ZMod 2) (s : Finset E)
    (x y : E → B → ZMod 2) (i : E × B) : ZMod 2 :=
  y i.1 i.2 + ∑ e ∈ s, test i e * (∑ j, x e j * y e j)

private lemma partial_sub (test : E × B → E → ZMod 2) (s : Finset E)
    (x y z : E → B → ZMod 2) :
    partialMap test s x (y - z) = partialMap test s x y - partialMap test s x z := by
  funext i
  simp only [partialMap, Pi.sub_apply, mul_sub, sum_sub_distrib]
  ring

variable [DecidableEq E]

private lemma extend_block (test : E × B → E → ZMod 2) {s : Finset E} {e : E}
    (he : e ∉ s) (x : E → B → ZMod 2) (u : B → ZMod 2) (y : E → B → ZMod 2)
    (i : E × B) :
    partialMap test (insert e s) (Function.update x e u) y i =
      partialMap test s x y i + test i e * (∑ j, u j * y e j) := by
  have hh :
      (∑ a ∈ s, test i a * (∑ j, Function.update x e u a j * y a j)) =
        ∑ a ∈ s, test i a * (∑ j, x a j * y a j) := by
    refine sum_congr rfl fun a ha => ?_
    rw [Function.update_of_ne (show a ≠ e from fun h => he (h ▸ ha))]
  rw [partialMap, sum_insert he, Function.update_self, hh, partialMap]
  ring

/-- Noninjectivity forces the old preimage of the update direction to have odd
pairing with the chosen block. -/
private lemma collision (test : E × B → E → ZMod 2) {s : Finset E} {e : E}
    (he : e ∉ s) (x : E → B → ZMod 2) (hx : Function.Injective (partialMap test s x))
    (u : B → ZMod 2)
    (hu : ¬ Function.Injective (partialMap test (insert e s) (Function.update x e u))) :
    ∃ z, partialMap test s x z = (fun i => test i e) ∧ (∑ j, u j * z e j) = 1 := by
  unfold Function.Injective at hu
  push_neg at hu
  obtain ⟨y, y', h, hne⟩ := hu
  let z := y - y'
  have hz : partialMap test (insert e s) (Function.update x e u) z = 0 := by
    rw [show z = y - y' from rfl, partial_sub, h, sub_self]
  have hid (i : E × B) :
      partialMap test s x z i + test i e * (∑ j, u j * z e j) = 0 := by
    rw [← extend_block test he, hz]
    rfl
  have hone : (∑ j, u j * z e j) = 1 := by
    have htwo : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases htwo (∑ j, u j * z e j) with hzero | hunit
    · exfalso
      apply hne
      apply hx
      apply sub_eq_zero.mp
      rw [← partial_sub]
      funext i
      simpa only [hzero, mul_zero, add_zero, Pi.zero_apply] using hid i
    · exact hunit
  refine ⟨z, ?_, hone⟩
  funext i
  have hi := hid i
  rw [hone, mul_one] at hi
  exact (eq_neg_of_add_eq_zero_left hi).trans (ZMod.neg_eq_self_mod_two _)

variable [Fintype E] [DecidableEq B]

private noncomputable def good (test : E × B → E → ZMod 2) (s : Finset E)
    (x : E → B → ZMod 2) : ℕ :=
  if Function.Injective (partialMap test s x) then 1 else 0

/-- For each old assignment we may average over the new block. -/
private lemma one_step (test : E × B → E → ZMod 2) {s : Finset E} {e : E}
    (he : e ∉ s) (x : E → B → ZMod 2) :
    Fintype.card (B → ZMod 2) * good test s x ≤
      2 * ∑ u, good test (insert e s) (Function.update x e u) := by
  by_cases hx : Function.Injective (partialMap test s x)
  · rw [good, if_pos hx, mul_one]
    let f := fun u => good test (insert e s) (Function.update x e u)
    by_cases h : ∀ u, Function.Injective (partialMap test (insert e s) (Function.update x e u))
    · have hsum : (∑ u, f u) = Fintype.card (B → ZMod 2) := by
        simp [f, good, h]
      change _ ≤ 2 * ∑ u, f u
      rw [hsum]
      omega
    push_neg at h
    obtain ⟨v, hv⟩ := h
    obtain ⟨z, hz, hvz⟩ := collision test he x hx v hv
    have pair (u : B → ZMod 2) : 1 ≤ f u + f (u + v) := by
      by_cases hu : Function.Injective (partialMap test (insert e s) (Function.update x e u))
      · have : f u = 1 := if_pos hu
        omega
      obtain ⟨w, hw, huw⟩ := collision test he x hx u hu
      have hwz : w = z := hx (hw.trans hz.symm)
      have ht : Function.Injective (partialMap test (insert e s) (Function.update x e (u + v))) := by
        intro a b hab
        by_contra hne
        obtain ⟨r, hr, hur⟩ := collision test he x hx (u + v) (fun hinj => hne (hinj hab))
        have hrz : r = z := hx (hr.trans hz.symm)
        rw [hwz] at huw
        rw [hrz] at hur
        simp only [Pi.add_apply, add_mul, sum_add_distrib, huw, hvz] at hur
        exact (by decide : (1 : ZMod 2) + 1 ≠ 1) hur
      have : f (u + v) = 1 := if_pos ht
      omega
    calc
      _ = ∑ _u : B → ZMod 2, (1 : ℕ) := by simp
      _ ≤ ∑ u, (f u + f (u + v)) := sum_le_sum fun u _ => pair u
      _ = 2 * ∑ u, f u := by
        have hshift : (∑ u, f (u + v)) = ∑ u, f u := Equiv.sum_comp (Equiv.addRight v) f
        rw [sum_add_distrib, hshift, two_mul]
  · rw [good, if_neg hx, mul_zero]
    exact Nat.zero_le _

/-- Swap an input block and an independent fresh block. -/
private def swapBlock (e : E) :
    Equiv.Perm ((E → B → ZMod 2) × (B → ZMod 2)) where
  toFun p := (Function.update p.1 e p.2, p.1 e)
  invFun p := (Function.update p.1 e p.2, p.1 e)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

/-- Averaging over the overwritten coordinate leaves the uniform count unchanged. -/
private lemma resample (e : E) (g : (E → B → ZMod 2) → ℕ) :
    (∑ x, ∑ u, g (Function.update x e u)) = Fintype.card (B → ZMod 2) * ∑ x, g x := by
  have h := Equiv.sum_comp (swapBlock (B := B) e) (fun p => g p.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simp only [swapBlock, Equiv.coe_fn_mk, sum_const, card_univ, smul_eq_mul] at h
  rw [← mul_sum] at h
  exact h

/-- Globally, adding one block loses at most a factor of two. -/
private lemma step_bound (test : E × B → E → ZMod 2) {s : Finset E} {e : E}
    (he : e ∉ s) :
    (∑ x, good test s x) ≤ 2 * ∑ x, good test (insert e s) x := by
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := B → ZMod 2))
  calc
    _ = ∑ x, Fintype.card (B → ZMod 2) * good test s x := mul_sum _ _ _
    _ ≤ ∑ x, 2 * ∑ u, good test (insert e s) (Function.update x e u) :=
      sum_le_sum fun x _ => one_step test he x
    _ = _ := by rw [← mul_sum, resample, mul_left_comm]

private lemma partial_bound (test : E × B → E → ZMod 2) (s : Finset E) :
    Fintype.card (E → B → ZMod 2) ≤ 2 ^ s.card * ∑ x, good test s x := by
  induction s using Finset.induction_on with
  | empty =>
      have hinj (x : E → B → ZMod 2) : Function.Injective (partialMap test ∅ x) := by
        intro y z h
        funext e j
        simpa [partialMap] using congrFun h (e, j)
      simp [good, hinj]
  | @insert e s he ih =>
      apply le_trans ih
      rw [card_insert_of_not_mem he, pow_succ, mul_assoc]
      exact Nat.mul_le_mul_left _ (step_bound test he)

/-- At least a fraction `2^(-card E)` of all block assignments give injective
binary maps. Written with integer counts, so the bound uses no rounding. -/
theorem injective_count (test : E × B → E → ZMod 2) :
    Fintype.card (E → B → ZMod 2) ≤
      2 ^ Fintype.card E *
        (univ.filter fun x : E → B → ZMod 2 =>
          Function.Injective (fun (y : E → B → ZMod 2) (i : E × B) =>
            y i.1 i.2 + ∑ e, test i e * (∑ j, x e j * y e j))).card := by
  rw [card_filter]
  simpa only [card_univ, good, partialMap] using partial_bound test univ

end Invert021
