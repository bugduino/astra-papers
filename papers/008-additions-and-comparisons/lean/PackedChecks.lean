import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fintype.Basic

/-!
Pack several distinct matrix-vector products in a single convolution.
Every individual matrix reads distinct kernel entries. Matrices on
different index sets need not be statistically independent.
-/

namespace PackedChecks

open Finset
variable {I A J K G : Type} [AddCommGroup G]

def OnPositions (S : Finset I) (x : I → G) : Prop :=
  ∀ i, x i ≠ 0 ↔ i ∈ S

def OnOthers (S : Finset I) (y : I → G) : Prop :=
  ∀ i, y i ≠ 0 ↔ i ∉ S

theorem same {S T : Finset I} {x y : I → G}
    (hx : OnPositions S x) (hy : OnOthers T y)
    (hcard : S.card = T.card) :
    (∀ i, (y - x) i ≠ 0) ↔ S = T := by
  classical
  constructor
  · intro hn
    have h : T ⊆ S := by
      intro i hi
      by_contra hm
      have hxi : x i = 0 := by
        by_contra h'
        exact hm ((hx i).mp h')
      have hyi : y i = 0 := by
        by_contra h'
        exact ((hy i).mp h') hi
      exact hn i (by simp [hxi, hyi])
    exact (eq_of_subset_of_card_le h hcard.le).symm
  · rintro rfl i
    by_cases h : i ∈ S
    · have h' : y i = 0 := by
        by_contra he
        exact ((hy i).mp he) h
      simpa [h'] using (hx i).mpr h
    · have h' : x i = 0 := by
        by_contra he
        exact h ((hx i).mp he)
      simpa [h'] using (hy i).mpr h

theorem unique {S : Finset I} {x y x' y' : I → G}
    (hx : OnPositions S x) (hy : OnOthers S y)
    (hx' : OnPositions S x') (hy' : OnOthers S y')
    (he : y - x = y' - x') : y = y' ∧ x = x' := by
  classical
  suffices hh : x = x' by
    exact ⟨sub_left_inj.mp (hh ▸ he), hh⟩
  funext i
  by_cases h : i ∈ S
  · have hyi : y i = 0 := by
      by_contra hn
      exact ((hy i).mp hn) h
    have hyi' : y' i = 0 := by
      by_contra hn
      exact ((hy' i).mp hn) h
    simpa [hyi, hyi'] using congrFun he i
  · have hxi : x i = 0 := by
      by_contra hn
      exact h ((hx i).mp hn)
    have hxi' : x' i = 0 := by
      by_contra hn
      exact h ((hx' i).mp hn)
    exact hxi.trans hxi'.symm

variable [Fintype A] [Fintype J]

theorem packed (S : A → Finset I) (hinj : Function.Injective S)
    (hc : ∀ a b, (S a).card = (S b).card)
    (x : A → J → I → G) (y : A → K → I → G)
    (hx : ∀ a j, OnPositions (S a) (x a j))
    (hy : ∀ a k, OnOthers (S a) (y a k))
    (H : (I → G) → ℤ)
    (hz : ∀ v, ¬ (∀ i, v i ≠ 0) → H v = 0)
    (z : A → J → ℤ) (a : A) (k : K) :
    (∑ b, ∑ j, H (y a k - x b j) * z b j) =
       ∑ j, H (y a k - x a j) * z a j := by
  classical
  apply sum_eq_single a
  · intro b _ hba
    apply sum_eq_zero
    intro j _
    have h : ¬ (∀ i, (y a k - x b j) i ≠ 0) :=
      fun hp => hba (hinj ((same (hx b j) (hy a k) (hc b a)).mp hp))
    rw [hz _ h, zero_mul]
  · simp

#print axioms same
#print axioms unique
#print axioms packed
end PackedChecks
