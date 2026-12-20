import PortMean
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
namespace Astra.Walk
noncomputable section
open Classical Finset
variable {n : ℕ}

abbrev Cube (n : ℕ) := Fin n → ZMod 2
lemma cube_card (n : ℕ) : Fintype.card (Cube n) = 2^n := by
  simp [Cube,Fintype.card_fun,ZMod.card]
def pair (x y : ZMod 2) : ℝ := if x*y = 0 then 1 else -1
def char (x y : Cube n) : ℝ := ∏ i, pair (x i) (y i)
lemma pair_add (x y z : ZMod 2) : pair x (y+z) = pair x y * pair x z := by
  have h (t : ZMod 2) : t = 0 ∨ t = 1 := by revert t; decide
  rcases h x with rfl|rfl <;> rcases h y with rfl|rfl <;> rcases h z with rfl|rfl <;>
    simp [pair,show (1:ZMod 2)+1 = 0 by decide]
lemma symm (x y : Cube n) : char x y = char y x := by simp [char,pair,mul_comm]
lemma action (x y z : Cube n) : char x (y+z) = char x y * char x z := by
  simp only [char,Pi.add_apply,pair_add,prod_mul_distrib]
@[simp] lemma trivial_char (x : Cube n) : char 0 x = 1 := by simp [char,pair]
lemma cancel (x : Cube n) : x + x = 0 := by
  ext i
  exact (by decide : ∀ a : ZMod 2, a+a=0) _
lemma sign_sq (x y : Cube n) : char x y ^ 2 = 1 := by
  rw [pow_two,← action,cancel,symm,trivial_char]
lemma sign_eq (x y : Cube n) : char x y = 1 ∨ char x y = -1 := by
  exact sq_eq_one_iff.mp (sign_sq _ _)

lemma balanced {x : Cube n} (h : x ≠ 0) : av (char x) = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by by_contra! e; exact h (funext e)
  let t : Cube n := Pi.single i 1
  have ht : char x t = -1 := by
    rw [char,prod_eq_single i]
    · simp [t,pair,hi]
    · intro j _ hj
      simp [t,Pi.single_eq_of_ne hj,pair]
    · simp
  have e := change (Equiv.addLeft t) (char x)
  simp only [Equiv.coe_addLeft,action,ht,scale] at e
  linarith

lemma ortho (x y : Cube n) :
    av (fun u => char u x * char u y) = if x = y then 1 else 0 := by
  simp only [← action,show ∀ u, char u (x+y) = char (x+y) u from fun _ => symm _ _]
  split
  · subst y; simp [cancel]
  · apply balanced
    intro he
    have := congrArg (fun z => x + z) he
    dsimp only at this
    rw [← add_assoc,cancel,zero_add,add_zero] at this
    exact ‹x ≠ y› this.symm

lemma av_sum {J I : Type} [Fintype I] [Fintype J] (f : J → I → ℝ) :
    av (fun i => ∑ j, f j i) = ∑ j, av (f j) := by
  simp only [av,div_eq_mul_inv,← sum_mul]
  rw [sum_comm]
def coeff (f : Cube n → ℝ) (u : Cube n) := av (fun i => char u i * f i)

lemma parseval (f : Cube n → ℝ) :
    energy f = ∑ u, (coeff f u)^2 := by
  have hh (i j : Cube n) :
      ∑ u, char u i * char u j = if i = j then (Fintype.card (Cube n):ℝ) else 0 := by
    have h := ortho i j
    rw [av,div_eq_iff (by positivity)] at h
    simpa [ite_mul] using h
  have he (u) : (coeff f u)^2 =
      av (fun i => av (fun j => (f i*f j)*(char u i*char u j))) := by
    rw [pow_two,coeff]
    simp only [av,div_eq_mul_inv]
    simp only [sum_mul,mul_sum]
    simp only [mul_assoc,mul_left_comm,mul_comm]
  simp_rw [he]
  rw [← av_sum]
  apply congrArg av
  funext i
  rw [← av_sum]
  simp only [← mul_sum,hh,mul_ite,mul_zero]
  simp [av,div_eq_mul_inv,pow_two, mul_assoc]
end
end Astra.Walk
