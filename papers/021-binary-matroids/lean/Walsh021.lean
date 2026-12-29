import Core021
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi

noncomputable section
namespace StrictRank
open Finset Matrix
open scoped Classical Matrix

abbrev Bit := ZMod 2
abbrev Word (E B : Type) := E → B → Bit

def signBit (x : Bit) : ℝ := if x = 0 then 1 else -1

@[simp] theorem sign_zero : signBit 0 = 1 := if_pos rfl
@[simp] theorem sign_one : signBit 1 = -1 := if_neg one_ne_zero
@[simp] theorem sign_abs (a : Bit) : |signBit a| = 1 := by simp [signBit,apply_ite abs]
theorem sign_mul (a b : Bit) : signBit (a+b) = signBit a * signBit b := by
  have two : ∀ a : Bit, a = 0 ∨ a = 1 := by decide
  rcases two a with rfl|rfl <;> rcases two b with rfl|rfl <;>
    simp [show (1:Bit)+1=0 by decide]
@[simp] theorem sign_self (a : Bit) : signBit a * signBit a = 1 := by
  simp [← sign_mul,show ∀ x : Bit, x+x=0 by decide]

variable {E B : Type} [Fintype E] [Fintype B]
def dotB (a b : B → Bit) : Bit := ∑ j, a j * b j
def dotW (x y : Word E B) : Bit := ∑ i, dotB (x i) (y i)
def walsh (E B : Type) [Fintype E] [Fintype B] : Matrix (Word E B) (Word E B) ℝ :=
  Matrix.of fun x y => signBit (dotW x y)

theorem dotW_add (u x y : Word E B) : dotW (u+x) y = dotW u y + dotW x y := by
  simp [dotW,dotB,add_mul,sum_add_distrib]

theorem walshOrth (y z : Word E B) :
    (∑ x, walsh E B x y * walsh E B x z) =
      if y = z then (Fintype.card (Word E B) : ℝ) else 0 := by
  by_cases eq : y = z
  · subst z
    simp [walsh]
  rw [if_neg eq]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp eq
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hi
  let u : Word E B := fun a b => if a=i ∧ b=j then 1 else 0
  have hu (w : Word E B) : dotW u w = w i j := by
    simp [dotW, dotB, u,ite_and,mul_ite,ite_mul,← ite_sum_zero]
  have neg : signBit (y i j) * signBit (z i j) = -1 := by
    rw [← sign_mul]
    exact if_neg ((show ∀ a b : Bit, a ≠ b → a+b ≠ 0 by decide) _ _ hj)
  let f (x : Word E B) := walsh E B x y * walsh E B x z
  have shift (x : Word E B) : f (u+x) = -f x := by
    simp only [f,walsh,of_apply,dotW_add,sign_mul,hu]
    rw [mul_mul_mul_comm,neg,neg_one_mul]
  have eqs : (∑ x, f x) = ∑ x, f (u+x) :=
    (Equiv.sum_comp (Equiv.addLeft u) f).symm
  simp_rw [shift] at eqs
  rw [sum_neg_distrib] at eqs
  change ∑ x, f x = 0
  linarith

theorem walshFrame (E B : Type) [Fintype E] [Fintype B] :
    (walsh E B)ᵀ * walsh E B = (Fintype.card (Word E B) : ℝ) • (1 : Matrix _ _ ℝ) := by
  ext y z
  simp only [Matrix.mul_apply,Matrix.transpose_apply,walshOrth,Matrix.smul_apply,
    smul_eq_mul,Matrix.one_apply,mul_ite,mul_one,mul_zero]
