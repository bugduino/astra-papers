import BoxSigned
import Limits
noncomputable section
namespace Candidate.Box
open Finset Filter
open scoped Classical ComplexConjugate

variable {R A : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A] {t : ℕ}

omit [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A] in
theorem entries_cont (n : ℕ) :
    Continuous (fun x : (R → A) → ℂ => tensorEntries x n) := by
  apply continuous_pi
  intro u
  exact continuous_finset_prod _ (fun b _ => continuous_apply _)

theorem from_exact {D : Set ((R → A) → ℂ)} {x : (R → A) → ℂ}
    {d : ℝ} (hd : 0 ≤ d) (hx : x ∈ closure D) {n : ℕ}
    (H : ∀ y ∈ D, Certified t (tensorEntries y n) (d^n)) :
    SignedCap t (tensorEntries x n) ((d * (Fintype.card A : ℝ)^t * mass x)^n) := by
  intro C σ
  have E := (cross_continuous (target C σ)).comp (entries_cont n (A := A) (R := R))
  have B := isClosed_le (E.norm.pow 2)
    (((continuous_const (y := d * (Fintype.card A : ℝ)^t)).mul mass_continuous).pow n)
  have he (y) : ‖cross (target C σ) (tensorEntries y n)‖ =
      ‖∑ z ∈ C.words, marked (σ z) (tensorEntries y n z)‖ := by
    have H' : cross (target C σ) (tensorEntries y n) =
        conj (cross (tensorEntries y n) (target C σ)) := by
      simp [cross,mul_comm]
    rw [H',Complex.norm_conj,target_cross]
  rw [← he]
  apply closure_minimal _ B hx
  intro y hy
  change ‖cross (target C σ) (tensorEntries y n)‖^2 ≤ _
  rw [he]
  exact (H y hy).copies hd C σ
end Candidate.Box
