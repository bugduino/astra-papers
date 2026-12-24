import Pins
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Explicit decay rate for replacing the zero pins by q^(-d). -/
noncomputable section
namespace Candidate
variable {q a : ℝ}

theorem convex_power (hq : 1 ≤ q) (ha : 0 ≤ a) (hb : a ≤ 1) (p : ℕ) :
    (1+(q-1)*a)^p - 1 ≤ (q^p-1)*a := by
  induction p with
  | zero => simp
  | succ p ih =>
    have h : 0 ≤ 1 + (q-1)*a := by nlinarith
    have e := mul_le_mul_of_nonneg_right ih h
    have f := mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (n := p) hq))
      (mul_nonneg (sub_nonneg.mpr hq) (mul_nonneg ha (sub_nonneg.mpr hb)))
    rw [pow_succ,pow_succ]
    linarith

def tiny (q d : ℕ) : ℂ := ((q : ℂ)^d)⁻¹

theorem leakage_small (Q : Type) [Fintype Q] [Nonempty Q] {p d : ℕ} (h : p ≤ d) :
    leakage Q p (tiny (Fintype.card Q) d) ≤ ((Fintype.card Q : ℝ)^d)⁻¹ := by
  let q := Fintype.card Q
  have hn : 1 ≤ q := Fintype.card_pos
  have hq : (1:ℝ) ≤ q := by exact_mod_cast hn
  have hd : (1:ℝ) ≤ (q : ℝ)^d := one_le_pow₀ hq
  have hp : (0:ℝ) < (q : ℝ)^d := by linarith
  have hz : ‖tiny q d‖ = ((q : ℝ)^d)⁻¹ := by simp [tiny,norm_pow]
  unfold leakage
  rw [Nat.cast_sub hn, Nat.cast_one, hz]
  have hi : ((q : ℝ)^d)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hd
  refine (convex_power hq (sq_nonneg _) (pow_le_one₀ (by positivity) hi) p).trans ?_
  have hle : (q : ℝ)^p - 1 ≤ (q : ℝ)^d := by
    linarith [pow_le_pow_right₀ hq h]
  apply (mul_le_mul_of_nonneg_right hle (sq_nonneg ((q : ℝ)^d)⁻¹)).trans
  rw [pow_two,← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]

/-- Absorb both leakage and the factor of two in the finite
perturbation inequality. All slack requirements are explicit. -/
theorem absorb {d m : ℕ} {c β z : ℝ} (hq : 4 ≤ q) (hc : 0 < c)
    (hl : 1 ≤ 4*c*d) (hu : 6*c ≤ 1) (hm : 3*c*d ≤ β*m)
    (hz : z ≤ (q^d)⁻¹) :
    2 * (q^((-2*β)*m) + z) ≤ q^((-2*c)*d) := by
  have h1 : 1 ≤ q := by linarith
  have h0 : 0 < q := by linarith
  have h₂ : q^((-2*β)*m) ≤ q^((-6*c)*d) :=
    Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  have h₃ : (q^d)⁻¹ ≤ q^((-6*c)*d) := by
    rw [← Real.rpow_natCast,← Real.rpow_neg h0.le]
    apply Real.rpow_le_rpow_of_exponent_le h1
    nlinarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) d)]
  have h₄ : 4 ≤ q^(4*c*d) :=
    hq.trans (by simpa using Real.rpow_le_rpow_of_exponent_le h1 hl)
  have E := mul_le_mul_of_nonneg_right h₄ (Real.rpow_nonneg h0.le ((-6*c)*d))
  rw [← Real.rpow_add h0,show 4*c*d + -6*c*d = -2*c*d by ring] at E
  linarith
end Candidate
