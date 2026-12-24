import BoxEncode
import SignedMoving
noncomputable section
namespace Candidate.Box
open Finset Filter
open scoped Classical ComplexConjugate

variable {A B I : Type} [Fintype I]

def Witness (u v : I → ℂ) (d : ℝ) : Prop :=
  ∃ (A B : Type) (_fa : Fintype A) (_ga : AddCommGroup A) (_fb : Fintype B)
    (_nb : Nonempty B) (e : I × B ↪ A),
    letI := _fa
    letI := _ga
    Obstruction (normalized (fiberLift e u)) (normalized (fiberLift e v)) d

theorem Witness.bound {u v : I → ℂ} {d : ℝ} (hd : 0 ≤ d) (H : Witness u v d) :
    ‖cross u v‖^2 ≤ d * mass u * mass v := by
  obtain ⟨A,B,fa,ga,fb,nb,e,E⟩ := H
  have K := (pow_le_pow_left₀ (norm_nonneg _) (cross_le u v) 2).trans (overlap_sq u v)
  rcases (mass_nn u).eq_or_lt with h|h
  · simpa only [← h,mul_zero,zero_mul] using K
  rcases (mass_nn v).eq_or_lt with t|t
  · simpa only [← t,mul_zero] using K
  have X : 0 < mass (fiberLift e u) := by rw [fiber_mass]; positivity
  have Y : 0 < mass (fiberLift e v) := by rw [fiber_mass]; positivity
  have L := unnormalize _ _ X Y (Obstruction.gap (unitScale_mass _ X) (unitScale_mass _ Y) hd E)
  rw [fiber_cross,fiber_mass,fiber_mass,norm_mul,Complex.norm_natCast,mul_pow] at L
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card B : ℝ)^2 by positivity)
  exact L.trans (le_of_eq (by ring))
end Candidate.Box
