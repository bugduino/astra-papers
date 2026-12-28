import MatchGame
import Mathlib.Algebra.Order.Ring.Pow

/-! Integer budgets for the matching simulation. Write k=8Jx²⁴.
The two row extractions can take k/2 and k/4 edges, leaving room
for the fragment of size 2J. -/
noncomputable section
namespace Comparison.Matching
open Finset Frag
open scoped Classical
variable {x J k M b D : ℕ} {R A z : ℝ}

theorem budget_pow (hA : 0 < A) (hr : 0 < R)
    {t : ℝ} (_ht : 0 < t) (h : 1 < R/A) (h' : 1 ≤ t*(R/A)^k) :
    Budget R A t k := by
  unfold Budget
  rw [pow_succ,← mul_assoc]
  exact h.trans_le (le_mul_of_one_le_left (by positivity) h')

theorem ratio_power (hx : 2 ≤ x) (hk : 0 < k) (j : ℕ) :
    ((k:ℝ)*x^(j+2))/((k:ℝ)*x^j) = (x:ℝ)^2 := by
  have hp : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  rw [pow_add]
  field_simp
  ring

theorem first_budget (hx : 2 ≤ x) (hk : 0 < k) (h : k = 2*J) :
    Budget (k*x^40) (k*x^38) (tiny k) J := by
  have hp : 0 < x := by omega
  have hh : (2:ℝ) ≤ x := by exact_mod_cast hx
  have he := ratio_power hx hk 38
  refine budget_pow (by positivity) (by positivity) (tiny_pos _) (by rw [he]; nlinarith) ?_
  rw [he,tiny,← pow_mul,← div_eq_inv_mul,one_le_div (by positivity),← h]
  exact pow_le_pow_left₀ (by norm_num) hh _

theorem second_budget (hx : 32 ≤ x) (hk : 0 < k) (hM : 2 ≤ M)
    (hu : M ≤ 2^x) :
    Budget (k*x^38) (k*x^36) (cut M (22*(2*J))) (2*J*x^24) := by
  have hp : 0 < x := by omega
  have hh : (2:ℝ) ≤ x := by exact_mod_cast (show 2 ≤ x by omega)
  have he := ratio_power (by omega : 2 ≤ x) hk 36
  refine budget_pow (by positivity) (by positivity) (cut_pos hM _)
    (by rw [he]; nlinarith) ?_
  have hmp : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  rw [he,cut,← div_eq_inv_mul,one_le_div (by positivity)]
  have hs : (M:ℝ) ≤ (2:ℝ)^x := by exact_mod_cast hu
  apply (pow_le_pow_left₀ (by positivity) hs _).trans
  rw [← pow_mul]
  have hl : 22*x ≤ x^24 := by
    have hh : x^2 ≤ x^24 := Nat.pow_le_pow_right hp (by decide)
    nlinarith
  exact le_trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (by nlinarith [Nat.mul_le_mul_left (2*J) hl] : x*(22*(2*J)) ≤ 2*J*x^24))
      (pow_le_pow_left₀ (by norm_num) (by nlinarith : (2:ℝ) ≤ (x:ℝ)^2) _)

lemma tiny_cut (hm : 2 ≤ M) {j i : ℕ} (h : i ≤ j) : cut M j ≤ tiny i := by
  unfold cut tiny
  exact inv_anti₀ (by positivity) ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h).trans
    (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hm) _))

theorem avoid_floor {u v : ℕ} {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (h : 2*(v:ℝ)*q ≤ 1)
    (hu : u ≤ J*v) : tiny J ≤ (1-q)^u := by
  have hstep : (2:ℝ)⁻¹ ≤ (1-q)^v := by
    have hh := one_add_mul_le_pow (a := -q) (by linarith) v
    rw [sub_eq_add_neg]
    linarith
  apply le_trans _ (pow_le_pow_of_le_one (by linarith : 0 ≤ 1-q) (by linarith) hu)
  rw [tiny,← inv_pow,mul_comm J v,pow_mul]
  exact pow_le_pow_left₀ (by positivity) hstep _

theorem error_budget (hx : 32 ≤ x) (hJ : x^2 ≤ J) (hk : k = 8*J*x^24)
    (hM : 2 ≤ M) (hlog : rounds M ≤ x) :
    (rounds M + 1 : ℝ)*tiny (2*J) + cut M (2*(2*J)) + cut M (13*(2*J)) <
      (1-((k:ℝ)*x^34)⁻¹)^((k*x)^2) / 10 := by
  have hx1 : 0 < x := by omega
  have hj1 : 0 < J := by nlinarith
  have hk0 : 0 < k := by rw [hk]; positivity
  have hx0 : (2:ℝ) ≤ x := by exact_mod_cast (show 2 ≤ x by omega)
  have he : 2*((↑(k*x^33:ℕ)):ℝ)*((k:ℝ)*x^34)⁻¹ ≤ 1 := by
    have hp : (0:ℝ) < x := by linarith
    push_cast
    rw [← div_eq_mul_inv,div_le_one (by positivity),show (34:ℕ) = 33+1 by rfl,pow_succ _ 33]
    nlinarith [mul_le_mul_of_nonneg_left hx0 (show (0:ℝ) ≤ k*x^33 by positivity)]
  have he' : ((k:ℝ)*x^34)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hk0)
      (one_le_pow₀ (by linarith)))
  have ht : (k*x)^2 ≤ J*(k*x^33) := by
    have hh : 8 ≤ x^7 := le_trans (by rw [pow_one]; omega : 8 ≤ x^1) (Nat.pow_le_pow_right (by omega) (by decide))
    calc
      _ = J*(k*x^26)*8 := by rw [hk]; ring
      _ ≤ J*(k*x^26)*x^7 := Nat.mul_le_mul_left _ hh
      _ = _ := by ring
  have hf := avoid_floor (by positivity) he' he ht
  have h1 := tiny_cut (j := 2*(2*J)) (i := 2*J) hM (by omega)
  have h2 := tiny_cut (j := 13*(2*J)) (i := 2*J) hM (by omega)
  have hu : 10*((rounds M:ℝ)+3) < 2^J := by
    have hh : 10*(rounds M+3) < J+1 := by nlinarith
    exact_mod_cast hh.trans_le (plus_one_le_two_pow J)
  have hh : ((rounds M:ℝ)+3)*tiny (2*J) < tiny J/10 := by
    rw [two_mul,tiny_add]
    have h3 : 10*((rounds M:ℝ)+3)*tiny J < 1 := by
      rwa [tiny,← div_eq_mul_inv,div_lt_one (by positivity)]
    nlinarith [mul_lt_mul_of_pos_right h3 (tiny_pos J)]
  linarith

theorem rounds_upper (M : ℕ) : M ≤ 2^rounds M :=
  (Nat.lt_pow_succ_log_self (by decide : 1 < 2) M).le

theorem col_budget (hM : 2 ≤ M) (hx : 2 + D*(1+4*rounds M) ≤ x)
    (hz : 0 < z) (hz' : z < b) (hD : 2 ≤ ((b:ℝ)/z)^D) (k : ℕ) :
    Budget b z (tiny k / (M:ℝ)^(2*(2*k))) (k*(x-2)) := by
  have hp := hz.trans hz'
  have hm : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have he := (one_lt_div hz).mpr hz'
  refine budget_pow hz hp (div_pos (tiny_pos _) (by positivity)) he ?_
  rw [tiny,div_eq_mul_inv,← mul_inv,← div_eq_inv_mul,one_le_div (by positivity)]
  have hh : (M:ℝ) ≤ (2:ℝ)^rounds M := by exact_mod_cast rounds_upper M
  calc
    _ ≤ (2:ℝ)^k * ((2:ℝ)^rounds M)^(2*(2*k)) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh _) (by positivity)
    _ = (2:ℝ)^(k*(1+4*rounds M)) := by rw [← pow_mul,← pow_add]; congr 1; ring
    _ ≤ (((b:ℝ)/z)^D)^(k*(1+4*rounds M)) := pow_le_pow_left₀ (by norm_num) hD _
    _ ≤ _ := by
      rw [← pow_mul]
      apply pow_le_pow_right₀ he.le
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left _ (by omega)

theorem row_bound {E X : Type} [Fintype E] [DecidableEq E] [Fintype X]
    {row : X → Finset E} {μ : X → ℝ} (S : X → Prop) (f : X → ℝ)
    (hx : 32 ≤ x) (hJ : x^2 ≤ J) (hk : k = 8*J*x^24)
    (hM : 2 ≤ M) (hm : Fintype.card E ≤ M) (hlog : rounds M ≤ x)
    (hlog' : rounds M * 2^24 ≤ x) (hc : Cap ((k:ℝ)*x^40) μ row) :
    mass μ (exceptional row μ f S ((k:ℝ)*x^34)⁻¹ ((k:ℝ)*x^36) ((k*x)^2) k) ≤ tiny k := by
  have hx1 : 0 < x := by omega
  have hj1 : 0 < J := by nlinarith
  have hk0 : 0 < k := by rw [hk]; positivity
  have hx' : (1:ℝ) ≤ x := by exact_mod_cast hx1
  have hm' := (rounds_upper M).trans (Nat.pow_le_pow_right (by decide : 0 < 2) hlog)
  have hup : J ≤ J*x^24 := Nat.le_mul_of_pos_right _ (by positivity)
  have hsize : 4*J*x^24 + 2*J + 2*J*x^24 ≤ k := by rw [hk]; nlinarith
  have hh : (rounds M:ℝ) * 2^24 ≤ ((k:ℝ)*x^34)⁻¹ * (k*x^38) := by
    calc
      _ ≤ (x:ℝ) := by exact_mod_cast hlog'
      _ ≤ (x:ℝ)^4 := by simpa using pow_le_pow_right₀ hx' (show 1 ≤ 4 by decide)
      _ = _ := by field_simp; ring
  have hq : ((k:ℝ)*x^34)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hk0) (one_le_pow₀ hx'))
  exact prepare_rows hc S f hM hm (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx' (by decide : 36 ≤ 38)) (by positivity))
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx' (by decide : 38 ≤ 40)) (by positivity))
    hh hq (tiny_pos _) (first_budget (by omega) hk0 (by rw [hk];ring))
    (second_budget hx hk0 hM hm') hsize (error_budget hx hJ hk hM hlog)

end Comparison.Matching
