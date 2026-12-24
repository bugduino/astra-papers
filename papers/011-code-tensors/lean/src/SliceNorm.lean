import RowBound

noncomputable section
namespace Candidate.Mask
open Finset
open scoped ComplexConjugate
variable {X Y Q : Type} [Fintype X] [Fintype Y] [Fintype Q] [DecidableEq Q] {n j : ℕ}

def applyRow (M : X → Y → ℂ) (g : Y → ℂ) (i : X) := ∑ k, M i k * g k

def Operator (M : X → Y → ℂ) (B : ℝ) :=
  ∀ (f : X → ℂ) (g : Y → ℂ), ‖cross f (applyRow M g)‖^2 ≤ B * mass f * mass g

theorem op_energy (M : X → Y → ℂ) (B : ℝ) (hb : 0 ≤ B) (h : Operator M B) (g : Y → ℂ) :
    mass (applyRow M g) ≤ B * mass g := by
  let y := applyRow M g
  have E := h y g
  rw [cross_self,Complex.norm_real,Real.norm_eq_abs,sq_abs] at E
  by_cases hn : 0 < mass y
  · apply le_of_mul_le_mul_left _ hn
    rw [← pow_two,mul_left_comm]
    simpa only [mul_assoc] using E
  have Ez : mass y = 0 := le_antisymm (le_of_not_gt hn) (mass_nn _)
  exact Ez.le.trans (mul_nonneg hb (mass_nn _))

theorem op_trace (M : X → Y → ℂ) (B : ℝ) (hb : 0 ≤ B) (h : Operator M B) :
    (traceSq M).re ≤ B * ∑ i, mass (M i) := by
  rw [trace_energy,Complex.ofReal_re,mass,Fintype.sum_prod_type,sum_comm,mul_sum]
  apply sum_le_sum
  intro i _
  let g := fun j => conj (M i j)
  have he : mass g = mass (M i) := by simp [mass,g]
  have H := op_energy M B hb h g
  rw [he] at H
  simp only [gramRows, mul_comm (conj _)]
  exact H

/-- In a leaf with l pins the allowed squared operator norm is
θ^l times the initial bound. No history or random variable is used. -/
def OpSlices {Q : Type} [Fintype Q] (p : Law) : (n : ℕ) →
    {X Y : Type} → [Fintype X] → [Fintype Y] → Block X Y Q n → ℝ → Prop
  | 0, _, _, _, _, M, B => Operator (fun i j => M i j default) B
  | n+1, _, _, _, _, M, B =>
    OpSlices p n (leftMove M) B ∧ OpSlices p n (rightMove M) B ∧
      ∀ a, OpSlices p n (slice M a) (p.θ * B)

omit [DecidableEq Q] in
theorem op_to_slices (p : Law) (M : Block X Y Q n) {B : ℝ} (hb : 0 ≤ B)
    (h : OpSlices p n M B) : Slices p n M B := by
  induction n generalizing X Y B with
  | zero =>
    rw [Slices]
    rw [OpSlices] at h
    simpa only [energy,Fintype.sum_unique,mass] using op_trace _ _ hb h
  | succ n ih =>
    rw [Slices]
    rw [OpSlices] at h
    exact ⟨ih _ hb h.1, ih _ hb h.2.1,fun a => ih _ (mul_nonneg p.pos.le hb) (h.2.2 a)⟩

end Candidate.Mask
