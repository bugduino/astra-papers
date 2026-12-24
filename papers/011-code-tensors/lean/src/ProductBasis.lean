import Combinations
import Pins
noncomputable section
namespace Candidate
open Finset
open scoped Classical ComplexConjugate
variable {R A : Type} [Fintype R] [DecidableEq R] [Fintype A]

theorem pure_cross (x y : R → A → ℂ) :
    cross (pure x) (pure y) = ∏ i, cross (x i) (y i) := by
  simp only [pure,cross,map_prod,Fintype.prod_sum,prod_mul_distrib]

variable {B : R → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
def frame (u : ∀ i, B i → A → ℂ) (v : ∀ i, B i) := pure (fun i => u i (v i))

omit [∀ i, Fintype (B i)] in
theorem frame_ortho {u : ∀ i, B i → A → ℂ} (h : ∀ i, Ortho (u i)) : Ortho (frame u) := by
  intro v w
  rw [frame,frame,pure_cross]
  by_cases e : v = w
  · subst w
    rw [if_pos rfl]
    exact prod_eq_one fun i _ => (h i _ _).trans (if_pos rfl)
  · rw [if_neg e]
    obtain ⟨j,hj⟩ := Function.ne_iff.mp e
    exact prod_eq_zero (mem_univ j) ((h j _ _).trans (if_neg hj))

omit [Fintype A] [∀ i, DecidableEq (B i)] in
theorem frame_expand (u : ∀ i, B i → A → ℂ) (c : ∀ i, B i → ℂ) :
    pure (fun i => mix (u i) (c i)) =
    mix (frame u) (fun v => ∏ i, c i (v i)) := by
  funext a
  simp only [frame,pure,mix,Fintype.prod_sum,prod_mul_distrib]

end Candidate
