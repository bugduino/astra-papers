import BoxGap
import Normalize
noncomputable section
namespace Candidate.Box
open Finset Filter
open scoped Classical ComplexConjugate

variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I]

def fiberLift (e : I × B ↪ A) (u : I → ℂ) : A → ℂ :=
  Function.extend e (fun x => u x.1) 0

theorem fiber_cross (e : I × B ↪ A) (u v : I → ℂ) :
    cross (fiberLift e u) (fiberLift e v) = (Fintype.card B : ℂ) * cross u v := by
  let f (a) := conj (fiberLift e u a) * fiberLift e v a
  change (∑ a, f a) = _
  have E : (∑ a, f a) = ∑ a ∈ univ.image e, f a := by
    symm
    apply sum_subset (subset_univ _)
    intro a _ ha
    have H : ¬∃ x, e x = a := fun ⟨x,h⟩ => ha (mem_image.mpr ⟨_,mem_univ x,h⟩)
    simp [f,fiberLift,Function.extend_apply' _ _ _ H]
  have F (x : I × B) : f (e x) = conj (u x.1) * v x.1 := by
    simp [f,fiberLift,e.injective.extend_apply]
  rw [E,sum_image e.injective.injOn,Fintype.sum_prod_type_right]
  simp [F,cross]

theorem fiber_mass (e : I × B ↪ A) (u : I → ℂ) :
    mass (fiberLift e u) = Fintype.card B * mass u := by
  apply Complex.ofReal_injective
  rw [← cross_self,fiber_cross,cross_self]
  simp

def normalized (u : A → ℂ) := unitScale u • u

theorem unnormalize (x y : A → ℂ) (hx : 0 < mass x) (hy : 0 < mass y) {d : ℝ}
    (h : ‖cross (normalized x) (normalized y)‖^2 ≤ d) :
    ‖cross x y‖^2 ≤ d * mass x * mass y := by
  have E : cross (normalized x) (normalized y) =
      conj (unitScale x) * (unitScale y * cross x y) := by
    rw [normalized,normalized,cross_smul]
    simp only [cross,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have X := unitScale_mass x hx
  have Y := unitScale_mass y hy
  rw [mass_smul] at X Y
  rw [E,norm_mul,norm_mul,Complex.norm_conj,mul_pow,mul_pow] at h
  have m := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hx.le) hy.le
  convert m using 1
  calc
    _ = ‖cross x y‖^2 * (‖unitScale x‖^2 * mass x) * (‖unitScale y‖^2 * mass y) := by rw [X,Y]; ring
    _ = _ := by ring
end Candidate.Box
