import WordSchur
import SliceNorm

noncomputable section
namespace Candidate
open Finset
open scoped Classical ComplexConjugate
variable {W X Y : Type} [Fintype X] [Fintype Y]

/-- Word expansion of a column of the transformed test, with no injectivity
requirement on the map from words to matrix entries. -/
def wordAction (V : Finset W) (a : W → X) (b : W → Y) (z : W → ℂ)
    (d : X → ℂ) (i : Y) : ℂ :=
  ∑ w ∈ V, if i = b w then z w * d (a w) else 0

theorem wordEnergy (V : Finset W) (a : W → X) (b : W → Y) (z : W → ℂ)
    {R S L : ℝ} (rows : ∀ i, ((V.filter (fun w => a w = i)).card:ℝ) ≤ R)
    (cols : ∀ i, ((V.filter (fun w => b w = i)).card:ℝ) ≤ S)
    (cap : ∀ w ∈ V, ‖z w‖ ≤ L) (d : X → ℂ) (hr : 0 ≤ R) (hs : 0 ≤ S) :
    mass (wordAction V a b z d) ≤ L^2 * R * S * mass d := by
  let y := wordAction V a b z d
  have B := wordSchur V a b z rows cols cap d (fun i => conj (y i))
  have E : (∑ w ∈ V, z w * d (a w) * conj (y (b w))) = cross y y := by
    conv => rhs; unfold cross; arg 2; ext i; rhs; unfold y wordAction
    simp only [mul_sum]
    rw [sum_comm (s := univ)]
    apply sum_congr rfl
    intro w _
    simp [mul_ite,mul_comm]
  rw [E,cross_self,Complex.norm_real,Real.norm_eq_abs,sq_abs] at B
  have G : mass (fun i => conj (y i)) = mass y := by simp [mass]
  rw [G,sq] at B
  by_cases h : 0 < mass y
  · exact le_of_mul_le_mul_right B h
  · exact (not_lt.mp h).trans (mul_nonneg (by positivity) (mass_nn _))

/-- The transformation may be any matrix, including a projector selected
after observing the words. For an orthogonal projector mass D is its rank. -/
theorem wordProjection (V : Finset W) (a : W → X) (b : W → Y) (z : W → ℂ)
    {R S L : ℝ} (rows : ∀ i, ((V.filter (fun w => a w = i)).card:ℝ) ≤ R)
    (cols : ∀ i, ((V.filter (fun w => b w = i)).card:ℝ) ≤ S)
    (cap : ∀ w ∈ V, ‖z w‖ ≤ L) (D : X × X → ℂ) (hr : 0 ≤ R) (hs : 0 ≤ S) :
    mass (fun p : X × Y => wordAction V a b z (fun x => D (p.1,x)) p.2) ≤
      L^2 * R * S * mass D := by
  simp only [mass,Fintype.sum_prod_type,mul_sum]
  apply sum_le_sum
  intro i _
  simpa only [mass,mul_sum] using wordEnergy V a b z rows cols cap (fun x => D (i,x)) hr hs
end Candidate
