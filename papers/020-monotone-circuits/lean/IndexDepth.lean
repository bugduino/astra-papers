import MaskFrames
import DepthPlan
import IndexLimit

/-! Communication cost in bits, from the entropy accounting with
natural logarithms. We also take care of zero-query problems. -/
noncomputable section
namespace Comparison.Lifting
open Depth Frag Real Filter
open scoped Classical
variable {x a ξ ν G r ε : ℝ} {m N n b : ℕ}

theorem log_cost_small (hx : 32 ≤ x) {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ x⁻¹) :
    -log (1-z) ≤ 2*x⁻¹ := by
  have hh : x⁻¹ ≤ 1/2 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have he : 0 < 1-z := by linarith
  have hi : (1-z)⁻¹ ≤ 1+2*z := by
    rw [← one_div,div_le_iff₀ he]; nlinarith
  rw [← log_inv]
  linarith [log_le_sub_one_of_pos (inv_pos.mpr he)]

theorem rates (s : Space N x (1/16)) (hm : 1 < (m:ℝ)) (hl : 1 ≤ log m)
    (ha : 0 < a) (ha' : a < 1/8) (hx : x = (m:ℝ)^(a/192)) (hc : 64/a ≤ x)
    (hr : x⁻¹ ≤ r) (hr' : r ≤ 1) :
    Rates (Fin m) N ((m:ℝ)^a) ((m:ℝ)^(2*a)) x⁻¹ r
      ((1-3*a)*log m) (x^24)⁻¹ (debit x) ((1+a)*log 2) := by
  have hx1 := s.hx
  have hx2 : 1 < x := by linarith
  have hp : 0 < x := by linarith
  have hm0 : 0 < (m:ℝ) := by linarith
  have hN := s.hn
  have hi : 64*x⁻¹ ≤ a := by
    rw [← div_eq_mul_inv,div_le_iff₀ hp,mul_comm]
    exact (div_le_iff₀ ha).mp hc
  have hcost : (x^24)⁻¹ * 6 * log N ≤ 6*x⁻¹ := by
    rw [mul_comm _ (6:ℝ),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [← div_eq_inv_mul,← one_div,div_le_div_iff₀ (by positivity) hp,one_mul]
    exact (mul_le_mul_of_nonneg_right s.logs.2 hp.le).trans (by
      rw [← sq]; exact pow_le_pow_right₀ hx2.le (by decide))
  have hl2 : 0 < log 2 := by linarith [log_two]
  refine ⟨by omega,by positivity,by positivity,by positivity,inv_lt_one_of_one_lt₀ hx2,
    ?_,hr',mul_nonneg (by linarith) (by linarith),by positivity,
    inv_le_one_of_one_le₀ (one_le_pow₀ hx2.le),by positivity,?_,?_⟩
  · rw [scale_eq hm hx 192 (by push_cast; ring)]
    apply le_trans _ (mul_le_mul_of_nonneg_right hr (by positivity))
    have hh : (rounds N:ℝ)*2^24 ≤ x := by linarith [s.hr,Nat.cast_nonneg (α:=ℝ) (rounds N)]
    apply hh.trans
    field_simp
    all_goals try rw [le_div_iff₀ (by positivity)]
    all_goals linarith [xp hx1 (show 3 < 192 by decide),show 0 ≤ x^3 by positivity]
  · rw [Fintype.card_fin,log_div hm0.ne' (by positivity),log_rpow hm0]
    linarith [mul_le_mul_of_nonneg_left hl ha.le,show 0 ≤ x⁻¹ by positivity]
  · unfold debit
    have hu : (x^24)⁻¹ ≤ x⁻¹ :=
      inv_anti₀ hp (by simpa using pow_le_pow_right₀ hx2.le (show 1 ≤ 24 by decide))
    have hb := log_cost_small hx1 (by positivity : 0 ≤ (x^96)⁻¹)
      (inv_anti₀ hp (by simpa using pow_le_pow_right₀ hx2.le (show 1 ≤ 96 by decide)))
    have hh := log_cost_small hx1 (inv_nonneg.mpr hp.le) le_rfl
    have hz : (x^24)⁻¹ * log 2 ≤ x⁻¹ :=
      (mul_le_of_le_one_right (by positivity : 0 ≤ (x^24)⁻¹) (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)] : log 2 ≤ 1)).trans hu
    linarith [mul_le_mul_of_nonneg_left log_two ha.le,show 0 ≤ x⁻¹ by positivity]

def DepthAt (n m b : ℕ) [NeZero m] (z : ℝ) :=
  ∀ (B A : Type) [Fintype B] [Nonempty B], Fintype.card B = b →
  ∀ {R : (Fin n → B) → A → Prop} (ht : ∀ w, ∃ a, R w a),
    z * dq ht * logb 2 m ≤ dc (Fin m) ht ∧
    dc (Fin m) ht ≤ (Nat.clog 2 m + Nat.clog 2 b) * dq ht

theorem depth_at [NeZero m] (hm : 1 < (m:ℝ))
    (ha : 0 < a) (he : 8*a ≤ ε)
    (hn : n*m ≤ N) (hg : 0 < G) (hg' : G ≤ b)
    (hc : Rates (Fin m) N ((m:ℝ)^a) ((m:ℝ)^(2*a)) x⁻¹ r
      ((1-3*a)*log m) (x^24)⁻¹ (debit x) ((1+a)*log 2))
    (hp : ∀ (B : Type) [Fintype B] [Nonempty B], Fintype.card B = b →
      PostTest N r G (Fin n) (Fin m) B)
    (hs : ∀ (B : Type) [Fintype B] [Nonempty B], Fintype.card B = b →
      Restore (Fin n) (Fin m) B ((m:ℝ)^(2*a)) ((m:ℝ)^a) G r
        ((1-3*a)*log m) (x^24)⁻¹ (debit x)) (ha' : a < 1/8) :
    DepthAt n m b (1-ε) := by
  intro B A _ _ hB R ht
  letI : DecidableEq B := Classical.decEq B
  have hh : (m:ℝ)^a ≤ m := (rpow_le_rpow_of_exponent_le hm.le
    (by linarith : a ≤ 1)).trans (rpow_one _).le
  have hd := deterministic_lower (by simpa using hn : Fintype.card (Fin n × Fin m) ≤ N)
    hc (hp B hB) (hs B hB) hg (by simpa using hh) (by rwa [hB]) ht
  refine ⟨?_,by simpa [bits,hB] using deterministic_upper (Fin m) ht⟩
  have hl := log_pos hm
  have he' : (1+a)*(1-ε) ≤ 1-3*a := by nlinarith
  have hh' := mul_le_mul_of_nonneg_right he' (by positivity : 0 ≤ log m*dq ht)
  rw [logb,← mul_div_assoc,div_le_iff₀ (by linarith [log_two])]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+a)
  linarith only [hd,hh']

end Comparison.Lifting
