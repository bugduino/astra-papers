import StationaryArray
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
noncomputable section
namespace Candidate
open Finset Filter
open scoped Classical

def bits (x : ℝ) := Real.log x / Real.log 2
def penalty (g W : ℝ) := Real.exp (g / W * Real.log 2)

theorem gap_iff {g W Q s : ℝ} (hw : 0 < W) (hq : 0 < Q) (hs : 0 < s) :
    g ≤ W * bits (Q / s) ↔ s ≤ Q / penalty g W := by
  have two : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [← div_le_iff₀' hw,bits,le_div_iff₀ two,
    Real.le_log_iff_exp_le (div_pos hq hs),le_div_iff₀ hs,
    le_div_iff₀ (show 0 < penalty g W from Real.exp_pos _),penalty,mul_comm]

theorem gap_power {g W Q s μ : ℝ} (hw : 0 < W) (hq : 0 < Q)
    (n : ℕ) (hm : 0 < μ) (hs : 0 < s)
    (H : (n:ℝ) * g ≤ W * bits (Q^n * μ / s)) :
    s ≤ (Q / penalty g W)^n * μ := by
  have E := (gap_iff hw (mul_pos (pow_pos hq n) hm) hs).mp H
  have e : penalty (n*g) W = penalty g W ^ n := by
    unfold penalty
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [e] at E
  simpa only [div_pow,div_mul_eq_mul_div] using E

variable {R A : Type} [Fintype R] [DecidableEq R] [Fintype A]

def FullGap (r n : ℕ) (y : (R → A) → ℂ) (Q g W : ℝ) : Prop :=
  ∀ C : HalfCode R A r, ∀ σ : (R → A) → Bool,
    let s := ‖∑ a ∈ C.words, marked (σ a) (y a)‖^2
    0 < s → (n:ℝ) * g ≤ W * bits (Q^n * mass y / s)

theorem FullGap.cap {r n : ℕ} {y : (R → A) → ℂ} {Q g W : ℝ}
    (h : FullGap r n y Q g W) (hw : 0 < W) (hq : 0 < Q) :
    SignedCap r y ((Q / penalty g W)^n * mass y) := by
  intro C σ
  have mh := mass_nn y
  have hp : 0 < penalty g W := Real.exp_pos _
  let s := ‖∑ a ∈ C.words, marked (σ a) (y a)‖^2
  by_cases hs : 0 < s
  · have m : 0 < mass y := by
      by_contra! h0
      have zero (i) : y i = 0 := by
        have E : ‖y i‖^2 ≤ mass y :=
          single_le_sum (f := fun a => ‖y a‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)
        exact norm_eq_zero.mp (by nlinarith [norm_nonneg (y i)])
      simp [s,zero,marked] at hs
    exact gap_power hw hq n m hs (h C σ hs)
  · exact (not_lt.mp hs).trans (by positivity)
end Candidate
