import MaskCost

/-! Payment of the exceptional mass at the first and all subsequent levels. -/
noncomputable section
namespace Comparison.Lifting
open Depth Frag Real Filter
open scoped Classical
variable {x y d ε t η : ℝ} {N l L : ℕ}

theorem Space.logs (s : Space N x ε) : 1/2 ≤ log N ∧ log N ≤ x := by
  have hn : (2:ℝ) ≤ N := by exact_mod_cast s.hn
  exact ⟨log_two.trans (log_le_log (by norm_num) hn),
    (log_le_log (by linarith : 0 < (N:ℝ)) (by linarith)).trans s.hb⟩

theorem Space.density (s : Space N x ε) (h : Portion x l L) (ht : (x^4)⁻¹ ≤ t) :
    0 < Cut.inflate t (x^144)⁻¹ l * (2*((N:ℝ)+1)) ∧
    log (Cut.inflate t (x^144)⁻¹ l * (2*((N:ℝ)+1))) ≤ L/x := by
  have hi := (inflate_log h s.hx ht).1
  have hh := s.cost h ht
  rw [log_div (by positivity) s.hε.ne'] at hh
  exact ⟨by positivity,by linarith [log_nonpos s.hε.le (by linarith [s.he])]⟩

theorem Portion.room (h : Portion x l L) (hx : 32 ≤ x) : 32*x ≤ L := by
  have h1 := xp hx (show 1 < 16 by decide)
  rw [pow_one] at h1
  exact h1.trans (h.min hx)

def Affordable (d η : ℝ) (N L : ℕ) :=
  0 < d ∧ 0 < η ∧ log d + 4*L*log N + log η ≤ -(L:ℝ)

theorem Space.first (s : Space N x ε) (L : ℕ) :
    Affordable 1 (cut N (98*L)) N L := by
  refine ⟨one_pos,cut_pos s.hn _,?_⟩
  rw [log_one,cut,log_inv,log_pow,Nat.cast_mul]
  push_cast
  linarith [mul_le_mul_of_nonneg_left s.logs.1 (Nat.cast_nonneg (α:=ℝ) L),
    Nat.cast_nonneg (α:=ℝ) L]

theorem Space.next (s : Space N x ε) (h : Portion x l L) (hd : 0 < d)
    (hd' : log d ≤ l/x) : Affordable d (tiny l + cut N (2*l)) N L := by
  have hx := s.hx
  have hp : 0 < x := by linarith
  have hl := h.room hx
  have hh := mul_le_mul_of_nonneg_left (xp hx (show 1 < 71 by decide))
    (Nat.cast_nonneg (α:=ℝ) L)
  rw [pow_one] at hh
  have ht : 32*(L:ℝ)*x ≤ l := by linarith [h.less hx]
  have hl' : 32*(L:ℝ) ≤ l := le_trans
    (le_mul_of_one_le_right (by positivity) (by linarith)) ht
  have he : (l:ℝ)/x ≤ l/32 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hx
  have hc : cut N (2*l) ≤ tiny l := by
    have hn : (2:ℝ) ≤ N := by exact_mod_cast s.hn
    exact inv_anti₀ (by norm_num) ((pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hn _).trans
      (pow_le_pow_right₀ (by linarith) (by omega)))
  have ht0 : 0 < tiny l := by unfold tiny; positivity
  have hpos := add_pos ht0 (cut_pos s.hn (2*l))
  have hi := log_le_log hpos (show tiny l + cut N (2*l) ≤ 2*tiny l by linarith)
  rw [log_mul (by norm_num) ht0.ne',tiny,log_inv,log_pow] at hi
  refine ⟨hd,hpos,?_⟩
  unfold tiny
  linarith [mul_le_mul_of_nonneg_left log_two (Nat.cast_nonneg (α:=ℝ) l),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
    mul_le_mul_of_nonneg_left s.logs.2 (Nat.cast_nonneg (α:=ℝ) L)]

theorem Space.loss (s : Space N x ε) (h : Portion x l L) (ht : (x^4)⁻¹ ≤ t)
    (hc : Affordable d η N L) :
    Cut.inflate t (x^144)⁻¹ l * d * ((cut N (4*L))⁻¹ * η) ≤ ε := by
  obtain ⟨hd,he,hc⟩ := hc
  obtain ⟨hi,hj⟩ := inflate_log h s.hx ht
  have hk := cut_pos s.hn (4*L)
  rw [← log_le_log_iff (by positivity) s.hε,log_mul (by positivity) (by positivity),
    log_mul hi.ne' hd.ne',log_mul (by positivity) he.ne',log_inv,cut,log_inv,log_pow]
  push_cast
  have hl : (L:ℝ)/x^34 ≤ L/32 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (x32 s.hx (by decide))
  linarith [s.hx,h.room s.hx,s.hl]

end Comparison.Lifting
