import MaskLoss

/-! Terminating a mask schedule by a spread test. -/
noncomputable section
namespace Comparison.Lifting
open Depth Frag Real Filter
open scoped Classical
variable {x v ρ R d ε : ℝ} {N l L : ℕ}

theorem Space.tail (s : Space N x ε) (h : Portion x l L) (hd : 0 < d)
    (hd' : log d ≤ L/x) : ε + d*((2/3:ℝ)^L + 3*tiny L) < 1/2 := by
  have hx := s.hx
  have hm := h.room hx
  have hc : log d ≤ L/32 := hd'.trans
    (div_le_div_of_nonneg_left (by positivity) (by norm_num) hx)
  have ht : tiny L ≤ (2/3:ℝ)^L := by
    unfold tiny; rw [← inv_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hv : d*(2/3:ℝ)^L < 16⁻¹ := by
    rw [← log_lt_log_iff (by positivity) (by norm_num),log_mul hd.ne' (by positivity),
      log_pow,log_inv]
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16),
      mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2/3))
        (Nat.cast_nonneg (α:=ℝ) L)]
  linarith [mul_le_mul_of_nonneg_left ht hd.le,s.he]

theorem Space.last {V B : Type} [Fintype V] [Fintype B] [Nonempty B]
    (s : Space N x ε) (h : Portion x l L) (hl : (L:ℝ) ≤ x^104)
    (hv : (x^3)⁻¹ ≤ v) (hr : x⁻¹ ≤ ρ) (hr' : x^192 ≤ R)
    (hn : Fintype.card V ≤ N) (hb : Fintype.card B ≤ x)
    (hd : 0 < d) (hd' : log (d/ε) ≤ L/x) (hd'' : log d ≤ L/x) :
    EndCost V B R ρ v d ε L := by
  have hx := s.hx
  have hm := h.room hx
  have hp : 0 < x := by linarith
  have hv' : 0 < v := lt_of_lt_of_le (by positivity) hv
  have he := s.hε
  have hb' : (0:ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  have hh : (rounds (Fintype.card V):ℝ)*2^24 ≤ x := by
    have hh : rounds (Fintype.card V) ≤ rounds N := Nat.succ_le_succ (Nat.log_mono_right hn)
    linarith [Nat.cast_le (α:=ℝ) |>.mpr hh,s.hr,Nat.cast_nonneg (α:=ℝ) (rounds N)]
  refine ⟨(x^160)⁻¹,(x^112)⁻¹,L,hh.trans ?_,?_,?_,s.tail h hd hd'',by positivity,
    inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)),?_,hh.trans ?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hr'
      (by norm_num : (0:ℝ) ≤ 2)) (by positivity))
    rw [← div_eq_inv_mul,le_div_iff₀ (by positivity)]
    linarith [xp hx (show 161 < 192 by decide),show 0 ≤ x^161 by positivity]
  · exact_mod_cast (show (0:ℝ) < L by linarith)
  · push_cast
    apply le_trans _ hv
    rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ x^3),
      xp hx (show 107 < 160 by decide),show 0 ≤ x^107 by positivity]
  · rw [← div_eq_inv_mul,div_le_iff₀ (by positivity),log_mul (by norm_num) (by positivity)]
    have hi : (L:ℝ)/x ≤ x^104 := le_trans
      (div_le_self (by positivity) (by linarith)) hl
    have he := pow_le_pow_right₀ (by linarith : 1 ≤ x) (show 106 ≤ 112 by decide)
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
      xp hx (show 104 < 105 by decide),xp hx (show 105 < 106 by decide),
      x32 hx (i:=104) (by decide)]
  · have hρ := lt_of_lt_of_le (by positivity : 0 < x⁻¹) hr
    have hh := div_le_div₀ hρ.le hr hb' hb
    have h1 := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hh
      (by positivity : 0 ≤ (x^112)⁻¹)) hb' hb
    apply le_trans _ (mul_le_mul h1
      (div_le_div_of_nonneg_right hv (by positivity : 0 ≤ 2*(x^160)⁻¹)) (by positivity)
      (by have := lt_of_lt_of_le (by positivity : 0 < x⁻¹) hr; positivity))
    field_simp
    rw [le_div_iff₀ (by positivity)]
    all_goals linarith [xp hx (show 119 < 160 by decide),show 0 ≤ x^119 by positivity]

end Comparison.Lifting
