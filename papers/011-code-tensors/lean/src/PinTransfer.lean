import Transfer
import Models

/-! The projected vector in 552. Each multiplier acts in a single row.
The comparison required on the right is an ordinary, unprojected comparison
with the zero pin, before any perturbation or compression. -/
noncomputable section
namespace Candidate
open Finset MvPolynomial
open scoped Classical
variable {R S Q : Type} [Fintype R] [AddCommGroup Q]

def meanShifts {N : ℕ} (D : Fin N → RowShift R Q) (x : ArrayOn R Q) : ArrayOn R Q :=
  fun a => (N : ℂ)⁻¹ * ∑ i, (D i).act x a

theorem mean_cost {N : ℕ} (D : Fin N → RowShift R Q) (s L : ℕ) :
    Set.MapsTo (meanShifts D) (closure {x | Arithmetic s L x})
      (closure {x | Arithmetic s (N*L) x}) := by
  apply Set.MapsTo.closure
  · intro x hx
    obtain ⟨ι, iι, p, hl, hp, hx⟩ := hx
    let z := (N : ℂ)⁻¹
    refine ⟨Fin N × ι, inferInstance, fun ij =>
        z • (D ij.1).transform (p ij.2), ?_,?_,?_⟩
    · rw [Fintype.card_prod,Fintype.card_fin]
      exact Nat.mul_le_mul_left N hl
    · intro ij
      exact scale_cost z ((D ij.1).cost (hp ij.2))
    · intro a
      rw [Fintype.sum_prod_type, meanShifts, mul_sum]
      apply sum_congr rfl
      intro i _
      have hscale (p : Poly (R × Q)) : measured (z • p) a = z * measured p a := by
        simp [measured, coeff_smul]
      simp only [hscale, RowShift.measure, RowShift.act, hx, mul_sum, z]
  · apply continuous_pi
    intro a
    exact continuous_const.mul (continuous_finset_sum _ (fun i _ =>
      continuous_const.mul (continuous_apply _)))

namespace HalfCode
variable [DecidableEq R] [Fintype Q] {r : ℕ} {I T : Finset R}
variable (C : HalfCode R Q r) (dis : Disjoint I T) (sz : I.card + T.card = r)
variable (hc : ∀ u ∈ C.words, ∀ v ∈ C.words, u + v ∈ C.words)

include hc in
theorem vector_cost (s L : ℕ) :
    Set.MapsTo (C.cut dis sz).project (closure {x | Arithmetic s L x})
      (closure {x | Arithmetic s (Fintype.card Q ^ (2 * (r-I.card)) * L) x}) := by
  obtain ⟨D,hD⟩ := C.product_count dis sz hc
  have E : (C.cut dis sz).project = meanShifts D := by
    funext x a
    rw [hD, meanShifts, Nat.cast_pow, div_eq_mul_inv, mul_comm]
  rw [E]
  exact mean_cost D s L

variable [DecidableEq Q]
include hc in
theorem vector_error (P : Finset ↥I) (a : ↥I → Q) (z : ℂ)
    {s L : ℕ} {ε : ℝ} (he : 0 ≤ ε)
    (test : ∀ y ∈ closure {y : ArrayOn ↥Iᶜ Q |
          Arithmetic s (Fintype.card Q ^ (2 * (r-I.card)) * L) y},
        ‖cross (C.contract I (pin P a 0)) y‖^2 ≤
          ε * mass (C.contract I (pin P a 0)) * mass y)
    (x : ArrayOn ↥Iᶜ Q) (hx : x ∈ closure {x | Arithmetic s L x}) :
    (1 - 2 * (ε + leakage Q P.card z)) * mass (pin P a z) ≤
        mass (pin P a z - (C.cut dis sz).compress x) := by
  apply pin_error _ _ _ _ _ he
  have E := test _ (C.vector_cost dis sz hc s L hx)
  rw [C.contract_eq dis sz] at E
  exact E
end HalfCode
end Candidate
