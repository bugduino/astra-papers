import CollisionBudget
import Mathlib.Algebra.Order.Floor.Ring
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {A C : Type} [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C] {n : ℕ}

def paint (f : Fin n → A → C) (a : Fin n → A) := fun i => f i (a i)

theorem paint_count {θ : ℝ} (pos : 0 < θ) (low : 1 ≤ θ * Fintype.card C)
    (x y : Fin n → A) :
    ((univ.filter (fun f : Fin n → A → C => paint f x = paint f y)).card : ℝ) ≤
      (Fintype.card (Fin n → A → C) : ℝ) * θ^(diffAt x y).card := by
  let g (i : Fin n) := hits C (x i) (y i)
  have E : univ.filter (fun f : Fin n → A → C => paint f x = paint f y) =
      Fintype.piFinset g := by
    ext f
    simp [Fintype.mem_piFinset,g,hits,paint,funext_iff]
  have pc : 0 < (Fintype.card C : ℝ) :=
    pos_of_mul_pos_right (zero_lt_one.trans_le low) pos.le
  rw [E,Fintype.card_piFinset,Fintype.card_pi,Nat.cast_prod,Nat.cast_prod,
    ← prod_const (s := diffAt x y),diffAt,prod_filter,← prod_mul_distrib]
  apply prod_le_prod (fun _ _ => Nat.cast_nonneg _)
  intro i _
  by_cases h : x i ≠ y i
  · rw [if_pos h]
    apply le_of_mul_le_mul_right _ pc
    have B : ((g i).card : ℝ) * Fintype.card C ≤ Fintype.card (A → C) := by
      exact_mod_cast hit_count (C := C) h
    rw [mul_assoc]
    exact B.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) low)
  · rw [if_neg h,mul_one]
    exact_mod_cast card_le_univ (g i)

theorem color_choice {θ : ℝ} (pos : 0 < θ) (hi : θ ≤ 1) :
    ∃ c : ℕ, 0 < c ∧ 1 ≤ θ * c ∧ θ * c ≤ 2 := by
  have E := Nat.le_ceil θ⁻¹
  have B := Nat.ceil_lt_add_one (inv_pos.mpr pos).le
  have V := mul_le_mul_of_nonneg_left E pos.le
  have U := mul_le_mul_of_nonneg_left B.le pos.le
  rw [mul_add,mul_one,mul_inv_cancel₀ pos.ne'] at U
  rw [mul_inv_cancel₀ pos.ne'] at V
  exact ⟨_,Nat.ceil_pos.mpr (inv_pos.mpr pos),V,by linarith⟩
end Candidate
