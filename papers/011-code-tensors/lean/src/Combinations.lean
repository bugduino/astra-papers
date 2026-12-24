import Fibers

/-! The finite linear comparison used for simultaneous readings in 536 and
540. The bound is required against the actual combined error. Bounds only
against the separate summands would not control cancellation. -/
noncomputable section
namespace Candidate
open Finset
open scoped ComplexConjugate

variable {I A : Type} [Fintype I] [Fintype A]

def mix (u : I → A → ℂ) (c : I → ℂ) (a : A) := ∑ i, c i * u i a

theorem mix_left (u : I → A → ℂ) (c : I → ℂ) (v : A → ℂ) :
    cross (mix u c) v = ∑ i, conj (c i) * cross (u i) v := by
  unfold mix cross
  simp only [map_sum, map_mul, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

theorem mix_right (u : I → A → ℂ) (c : I → ℂ) (v : A → ℂ) :
    cross v (mix u c) = ∑ i, c i * cross v (u i) := by
  unfold mix cross
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

variable [DecidableEq I]

def Ortho (u : I → A → ℂ) := ∀ i j, cross (u i) (u j) = if i = j then 1 else 0

theorem mix_mass {u : I → A → ℂ} (h : Ortho u) (c : I → ℂ) :
    mass (mix u c) = mass c := by
  apply Complex.ofReal_injective
  rw [← cross_self, ← cross_self, mix_left]
  unfold Ortho at h
  simp only [mix_right, h, mul_ite, mul_one, mul_zero]
  simp [cross]

namespace Cut
variable {B T : Type} [Fintype B] [Fintype T]
variable (C : Cut A T B)
omit [Fintype A] [Fintype B] [Fintype T] [DecidableEq I] in
theorem up_mix (u : I → A → ℂ) (c : I → ℂ) :
    C.up (mix u c) = mix (fun i => C.up (u i)) c := by
  ext1 b
  by_cases h : ∃ p, C.encode p = b
  · obtain ⟨⟨a,t⟩,rfl⟩ := h
    simp [mix]
  · simp [mix,C.up_off _ h]

theorem near_isometry {u : I → A → ℂ} (hu : Ortho u) (c : I → ℂ)
    {ε : ℝ} (he : 0 ≤ ε) (y : B → ℂ)
    (test : ∀ i, ‖cross (C.up (u i)) y‖^2 ≤ ε * Fintype.card T * mass y) :
    (1 - (Fintype.card I : ℝ) * ε) * Fintype.card T * mass (mix u c) ≤
      mass (C.up (mix u c) - y) := by
  rw [mul_assoc, ← C.up_mass]
  apply residual (mul_nonneg (Nat.cast_nonneg (Fintype.card I)) he)
  rw [up_mass, mix_mass hu, up_mix, mix_left]
  have H := norm_sum_le univ (fun i => conj (c i) * cross (C.up (u i)) y)
  simp only [norm_mul, Complex.norm_conj] at H
  have H' := sum_mul_sq_le_sq_mul_sq univ (fun i => ‖c i‖)
    (fun i => ‖cross (C.up (u i)) y‖)
  apply (pow_le_pow_left₀ (norm_nonneg _) H 2).trans
  apply H'.trans
  have bound := sum_le_sum (s := univ) (fun i _ => test i)
  rw [sum_const,card_univ,nsmul_eq_mul] at bound
  exact (mul_le_mul_of_nonneg_left bound (mass_nn c)).trans (le_of_eq (by ring))
end Cut
end Candidate
