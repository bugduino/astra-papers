import SparseCount
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! Explicit polynomial choices for the sharp exponent. A single slowly
growing parameter R controls the scale gaps and all losses. -/
noncomputable section
namespace Sparse
open Finset Filter
open Real (log exp)
variable {u : ℕ} {N R S l σ a L : ℝ}

def deg (u : ℕ) := 2*u+2
def slack (u : ℕ) := (deg u+1)*u+1

theorem deg_le_slack (hu : 0 < u) : deg u ≤ slack u :=
  le_trans (Nat.le_succ _) ((Nat.le_mul_of_pos_right _ hu).trans (Nat.le_succ _))

theorem factor_slack (u : ℕ) : (u+1)*u+u+1 ≤ slack u := by
  unfold slack deg
  nlinarith

structure Scale (u : ℕ) (N R S l σ : ℝ) : Prop where
  hu : 0 < u
  hr : 4 < R
  hn : R^(deg u) ≤ N
  hs : 0 < S
  ht : R^(slack u)*S ≤ 1
  hl : 0 < l
  hls : 2*l ≤ R*S
  hσ : 0 < σ
  hσ' : σ ≤ 1/8
  hlevel : levelC ((S^u * R^(slack u))⁻¹ * (2*N)^u) ≤ R
  herr : 3*(u:ℝ)+1 ≤ σ^2*R

namespace Scale
variable (h : Scale u N R S l σ)
include h
theorem pos : 0 < R := by linarith [h.hr]
theorem one : 1 ≤ R := by linarith [h.hr]
theorem n : 1 ≤ N := (one_le_pow₀ h.one).trans h.hn
theorem s : S ≤ 1 := (le_mul_of_one_le_left h.hs.le (one_le_pow₀ h.one)).trans h.ht
theorem τ : 0 < S^u * R^(slack u) := mul_pos (pow_pos h.hs _) (pow_pos h.pos _)
theorem τ' : S^u * R^(slack u) ≤ 1 := by
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (pow_le_of_le_one h.hs.le h.s h.hu.ne')
    (pow_nonneg h.pos.le _)).trans h.ht

theorem ls (j : ℕ) (hj : j+1 ≤ slack u) : R^j*(2*l) ≤ 1 := by
  calc
    _ ≤ R^j*(R*S) := mul_le_mul_of_nonneg_left h.hls (pow_nonneg h.pos.le _)
    _ = R^(j+1)*S := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one hj) h.hs.le).trans h.ht

theorem small : R*(2*l) ≤ 1 := by
  have hh : 1+1 ≤ slack u := by have := h.hu; unfold slack deg; nlinarith
  simpa only [pow_one] using h.ls 1 hh

theorem rates : Rates R⁻¹ l σ (S^u * R^(slack u)) := by
  refine ⟨h.hl,?_,?_,h.hσ,h.hσ',h.τ⟩
  · rw [lt_inv_comm₀ h.hl h.pos,lt_inv_comm₀ h.pos h.hl]
    have hh := h.small
    rw [← one_div,lt_div_iff₀ h.pos]
    linarith
  · rw [← one_div,div_lt_div_iff₀ h.pos (by norm_num : (0:ℝ)<2)]
    linarith [h.hr]

theorem size : (2*l / (R^(deg u))⁻¹)^u < S^u * R^(slack u) := by
  have hr := h.pos
  have hl := h.hl
  have hs := h.hs
  rw [div_inv_eq_mul]
  calc
    _ ≤ (R*S*R^(deg u))^u :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h.hls (by positivity)) _
    _ = S^u * R^((deg u+1)*u) := by rw [pow_mul,pow_succ]; ring
    _ < _ := mul_lt_mul_of_pos_left
      (pow_lt_pow_right₀ (by linarith [h.hr] : 1 < R) (Nat.lt_succ_self _)) (pow_pos hs _)

theorem low : lowTerm u N (S^u * R^(slack u))⁻¹ (2*(R^(deg u))⁻¹) R ≤ 3/R := by
  have hr := h.pos
  have hn := h.n
  have hh : 1 ≤ (S^u * R^(slack u))⁻¹ * (2*N)^u :=
    one_le_mul_of_one_le_of_one_le ((one_le_inv₀ h.τ).mpr h.τ') (one_le_pow₀ (by linarith))
  have hl := levelC_pos hh
  unfold lowTerm
  have hdiv : N⁻¹ ≤ (R^(deg u))⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le (pow_pos hr _) h.hn
  apply le_trans (mul_le_mul (pow_le_pow_left₀ (mul_nonneg hr.le hl.le)
    (mul_le_mul_of_nonneg_left h.hlevel hr.le) u)
    (add_le_add le_rfl hdiv) (by positivity) (by positivity))
  rw [← sq,← pow_mul]
  change R^(2*u)*(2*(R^(2*u+2))⁻¹ + (R^(2*u+2))⁻¹) ≤ _
  rw [pow_add]
  rw [← div_eq_mul_inv, ← one_div, ← add_div, ← mul_div_assoc,
    div_le_div_iff₀ (by positivity) hr]
  nlinarith [mul_le_mul_of_nonneg_left (show R ≤ R^2 by nlinarith [h.one]) (pow_pos hr (2*u)).le]

theorem high : (R*(2*l))^u * (S^u * R^(slack u))⁻¹ ≤ 1/R := by
  have hr := h.pos
  have hs := h.hs
  have hl := h.hl
  rw [← div_eq_mul_inv,div_le_div_iff₀ h.τ hr,one_mul]
  calc
    _ ≤ (R*(R*S))^u * R := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h.hls hr.le) _) hr.le
    _ = S^u * R^(2*u+1) := by rw [pow_succ,pow_mul,sq]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ h.one (by have := deg_le_slack h.hu; unfold deg at this; omega))
      (by positivity)

theorem core_rates : CoreRates (2*l) (2*R⁻¹) (remain (2*R⁻¹) (l/R⁻¹)) N
    (R^(deg u))⁻¹ (S^u * R^(slack u)) σ R u := by
  have H := h.rates
  have hr := h.pos
  have hm := remain_bounds H.θ₂pos H.θ₂lt H.rpos H.rlt
  refine ⟨H.l₂pos,H.l₂lt,H.θ₂pos,H.θ₂lt,hm.1,hm.2,?_,h.n,?_,h.τ,h.τ',h.size,
    h.one,?_,h.small,h.hσ,?_⟩
  · have hh := sub_pos.mpr H.l₂lt
    unfold remain
    rw [H.combine]
    have hx : 2*R⁻¹ * (1 - l/R⁻¹) = 2*R⁻¹ - 2*l := by rw [mul_sub,mul_one,H.combine]
    rw [hx]
    field_simp
    ring
  · rw [← one_div,le_div_iff₀ (pow_pos hr _),mul_comm]
    exact h.ls _ (by have := h.hu; unfold slack; nlinarith)
  · unfold weight
    have hh := h.hr
    have hpos := mul_pos H.θ₂pos (sub_pos.mpr H.θ₂lt)
    rw [← one_div,div_le_iff₀ hpos]
    rw [← mul_assoc,show R*(2*R⁻¹) = 2 by field_simp]
    have he : 2*R⁻¹ ≤ 1/2 := by rw [← div_eq_mul_inv,div_le_div_iff₀ hr (by norm_num : (0:ℝ)<2)]; linarith
    linarith
  · unfold smoothing
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left h.low (Nat.cast_nonneg u)) h.high) ?_
    rw [← mul_div_assoc,← add_div,div_le_iff₀ hr]
    linarith [h.herr]

end Scale
end Sparse
