import TraceTransfer

/-! The scale of equation (2) in 551. -/
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {S Q T B : Type} [Fintype S] [DecidableEq S] [Fintype Q] [Fintype T]

def Cut.raw (C : Cut (S → Q) T B) (x : (S → Q) × B → ℂ) (p : (S → Q) × (S → Q)) :=
  C.down (fun y => x (p.1,y)) p.2

theorem Cut.raw_scale [Nonempty T] (C : Cut (S → Q) T B) (D : S → Q → Q → ℂ)
    (x : (S → Q) × B → ℂ) :
    onColumns D (C.raw x) = (Fintype.card T : ℂ) • onColumns D (C.compressCols x) := by
  funext p
  simp only [onColumns,Cut.raw,Cut.compressCols,Cut.compress,Pi.smul_apply,smul_eq_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_left_comm,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne' : (Fintype.card T : ℂ) ≠ 0)]

theorem no_action [DecidableEq Q] (x : (S → Q) × B → ℂ) :
    onColumns (fun _ i j => if i = j then 1 else 0) x = x := by
  funext p
  simp [onColumns,delta_product,ite_mul]

theorem diag_rescale {A : Type} [Fintype A] (z : ℂ) (G : A × A → ℂ) {k : ℝ}
    (h : (∑ i, ‖G (i,i)‖)^2 ≤ k * mass G) :
    (∑ i, ‖(z • G) (i,i)‖)^2 ≤ k * mass (z • G) := by
  simp only [Pi.smul_apply,smul_eq_mul,norm_mul,← mul_sum,mul_pow,mass_smul]
  rw [mul_left_comm k]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

theorem diag_unsquare {A : Type} [Fintype A] {q c : ℝ} (hq : 0 < q)
    (j d : ℕ) (G : A × A → ℂ)
    (h : (∑ i, ‖G (i,i)‖)^2 ≤ q^((-2*c)*d) * q^j * mass G) :
    (∑ i, ‖G (i,i)‖) ≤ q^(-c*d) * q^((j : ℝ)/2) * Real.sqrt (mass G) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (mass_nn _),← Real.rpow_mul_natCast hq.le,
    ← Real.rpow_mul_natCast hq.le]
  push_cast
  rw [show -c * (d : ℝ) * 2 = -2*c*d by ring,div_mul_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0),
    Real.rpow_natCast]
  exact h

end Candidate
