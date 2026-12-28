import IndexFrame
import FragTests

/-! Rounding and density charges for a cascade. The auxiliary scale x
is m^(a/192). The first fragment length is exactly L₁ of Lemma 6.7.
The inequalities use natural logarithms. -/
noncomputable section
namespace Comparison.Lifting
open Depth Frag Real Filter
open scoped Classical
variable {x y d ε t : ℝ} {N l L : ℕ}

theorem log_two : (1:ℝ)/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at h
  linarith

theorem xp (hx : 32 ≤ x) {i j : ℕ} (h : i < j) : 32*x^i ≤ x^j := by
  have hh : 1 ≤ x := by linarith
  have hq := pow_le_pow_right₀ hh h
  rw [pow_succ'] at hq
  exact (mul_le_mul_of_nonneg_right hx (pow_nonneg (by linarith) _)).trans hq

theorem x32 (hx : 32 ≤ x) {i : ℕ} (h : 0 < i) : 32 ≤ x^i :=
  hx.trans (by simpa using pow_le_pow_right₀ (by linarith : 1 ≤ x) h)

def len (l : ℕ) (x : ℝ) := ⌈max (x^24) ((l:ℝ)/x^96)⌉₊

structure Portion (x : ℝ) (l L : ℕ) : Prop where
  long : x^96 ≤ l
  ge : (l:ℝ) ≤ L*x^96
  le : (L:ℝ)*x^72 ≤ 2*l
  base : x^24 ≤ L

theorem portion (hx : 32 ≤ x) (hl : x^96 ≤ l) : Portion x l (len l x) := by
  have hp : 0 < x := by linarith
  have h1 : x^72 ≤ x^96 := pow_le_pow_right₀ (by linarith : 1 ≤ x) (by decide)
  have hc := Nat.le_ceil (max (x^24) ((l:ℝ)/x^96))
  refine ⟨hl,(div_le_iff₀ (by positivity)).mp ((le_max_right _ _).trans hc),?_,
    (le_max_left _ _).trans hc⟩
  have h2 : max (x^24) ((l:ℝ)/x^96) ≤ l/x^72 := by
    refine max_le ?_ (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) h1)
    rw [le_div_iff₀ (by positivity),← pow_add]; exact hl
  have hi := Nat.ceil_lt_add_one (by positivity : 0 ≤ max (x^24) ((l:ℝ)/x^96))
  have hh : (len l x:ℝ)-1 ≤ l/x^72 := by unfold len; linarith
  rw [le_div_iff₀ (by positivity)] at hh
  linarith

theorem Portion.min (h : Portion x l L) (hx : 32 ≤ x) : x^16 ≤ L :=
  (pow_le_pow_right₀ (by linarith : 1 ≤ x) (by decide : 16 ≤ 24)).trans h.base

theorem Portion.pay (h : Portion x l L) (_hx : 32 ≤ x) : (L:ℝ)*x^72 ≤ 2*l := h.le

theorem Portion.less (h : Portion x l L) (hx : 32 ≤ x) :
    (L:ℝ)*x^71 ≤ l :=
  le_of_mul_le_mul_right (by rw [mul_assoc,← pow_succ]; exact h.le.trans (by rw [mul_comm (2:ℝ)]; exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))) (by linarith : 0 < x)

theorem inflate_log (h : Portion x l L) (hx : 32 ≤ x) (ht : (x^4)⁻¹ ≤ t) :
    0 < Cut.inflate t (x^144)⁻¹ l ∧
    log (Cut.inflate t (x^144)⁻¹ l) ≤ L / x^34 := by
  have hp : 0 < x := by linarith
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  let z := (x^144)⁻¹ / t
  have hz : z ≤ (x^140)⁻¹ := by
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) ht).trans ?_
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity),← pow_add,one_mul]
  have hz0 : 0 ≤ z := by unfold z; positivity
  have hz1 : z ≤ 1/2 := hz.trans (by
    rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith [x32 hx (i:=140) (by decide)]))
  have hz2 : 0 < 1-z := by linarith
  have hlog : log (1-z)⁻¹ ≤ 2*(x^140)⁻¹ := by
    have hh : (1-z)⁻¹ ≤ 1+2*z := by
      rw [← one_div,div_le_iff₀ hz2]; nlinarith
    linarith [log_le_sub_one_of_pos (inv_pos.mpr hz2)]
  unfold Cut.inflate
  refine ⟨pow_pos (inv_pos.mpr hz2) _,?_⟩
  rw [log_pow]
  apply (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg l)).trans
  apply (mul_le_mul_of_nonneg_right h.ge (by positivity)).trans
  rw [← div_eq_mul_inv,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have he : 2 ≤ x^10 := by linarith [x32 hx (i:=10) (by decide)]
  linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (L:ℝ)*x^130)]

structure Space (N : ℕ) (x ε : ℝ) : Prop where
  hn : 2 ≤ N
  hx : 32 ≤ x
  hr : (rounds N:ℝ)*2^25 ≤ x
  hb : log (2*((N:ℝ)+1)) ≤ x
  hε : 0 < ε
  he : ε ≤ 1/16
  hl : -log ε ≤ x

theorem Space.cost (s : Space N x ε) (h : Portion x l L) (ht : (x^4)⁻¹ ≤ t) :
    log (Cut.inflate t (x^144)⁻¹ l * (2*((N:ℝ)+1))/ε) ≤ L / x := by
  have hx := s.hx
  have hp : 0 < x := by linarith
  obtain ⟨hi,hj⟩ := inflate_log h hx ht
  rw [log_div (by positivity) s.hε.ne',log_mul hi.ne' (by positivity)]
  have he : (L:ℝ)/x^34 ≤ L/x/2 := by
    rw [show (L:ℝ)/x/2 = L/(x*2) by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by have hi := xp hx (show 1 < 34 by decide); rw [pow_one] at hi; linarith)
  have hl : 4*x ≤ (L:ℝ)/x := by
    rw [le_div_iff₀ hp]
    linarith [xp hx (show 2 < 16 by decide),h.min hx,sq_nonneg x]
  linarith [s.hb,s.hl]

end Comparison.Lifting
