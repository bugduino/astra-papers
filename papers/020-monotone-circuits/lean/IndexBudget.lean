import IndexGame
import MatchBudgets
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Numerical estimates for the row preparation in the triangle simulation.
We choose the exception tolerance using a hypothesized violating width,
so the cost of the additive error is visible even at width one. -/
noncomputable section
namespace Comparison.Lifting
open Finset Depth Real
open scoped Classical
variable {m x a : ℝ} {w k l u J N t : ℕ} {D : ℝ}

def loss (m a : ℝ) (w : ℕ) := (m^((1-7*a)*w))⁻¹
def old (a : ℝ) (w : ℕ) := ⌊(1-4*a)*w⌋₊
def extra (a : ℝ) (w : ℕ) := ⌊a*w⌋₊
def limit (a : ℝ) (w : ℕ) := ⌊(1-2*a)*w⌋₊
def pieces (a D : ℝ) (w : ℕ) := ⌊(a^2/(100*D))*w⌋₊

theorem initial_budget (hm : 1 < m) (ha : 0 < a) (ha' : a < 1/8) (hw : 0 < w) :
    Frag.Budget m (m^(3*a)) (loss m a w) (old a w) := by
  have hp : 0 < m := by linarith
  have hw' : (0:ℝ) < w := by exact_mod_cast hw
  unfold Frag.Budget loss old
  rw [← div_eq_inv_mul,one_lt_div (by positivity),
    show m/m^(3*a) = m^(1-3*a) by rw [Real.rpow_sub hp,rpow_one],
    ← rpow_mul_natCast (by positivity),Nat.cast_add,Nat.cast_one]
  apply rpow_lt_rpow_of_exponent_lt hm
  have hi := Nat.lt_floor_add_one ((1-4*a)*w)
  have he := mul_lt_mul_of_pos_left hi (by linarith : 0 < 1-3*a)
  nlinarith [show 0 ≤ a^2*w by positivity]

theorem more_budget (hm : 1 < m) (ha : 0 < a) (hD : 1 ≤ D)
    (hN : 2 ≤ N) (hn : (N:ℝ) ≤ m^D) (w : ℕ) :
    Frag.Budget (m^(3*a)) (m^(2*a)) (Frag.cut N (22*(2*pieces a D w))) (extra a w) := by
  have hp : 0 < m := by linarith
  have hD' : 0 < D := by linarith
  have hnp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold Frag.Budget Frag.cut extra
  rw [← div_eq_inv_mul,one_lt_div (by positivity),← Real.rpow_sub hp,
    show 3*a-2*a=a by ring,← rpow_mul_natCast (by positivity),Nat.cast_add,Nat.cast_one]
  apply lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) hn _)
  rw [← rpow_mul_natCast hp.le]
  apply rpow_lt_rpow_of_exponent_lt hm
  have hh : (pieces a D w:ℝ) ≤ (a^2/(100*D))*w := Nat.floor_le (by positivity)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hh
  have h1 := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one (a*w)) ha
  have h2 := mul_nonneg hD'.le (Nat.cast_nonneg (α := ℝ) (pieces a D w))
  push_cast
  linarith

theorem piece_cost (ha : 0 < a) (ha' : a < 1/8) (hD : 1 ≤ D) (w : ℕ) :
    old a w + 2*pieces a D w + extra a w ≤ limit a w := by
  have hp : 0 < D := by linarith
  have hu : (old a w:ℝ) ≤ (1-4*a)*w := Nat.floor_le
    (mul_nonneg (by linarith) (Nat.cast_nonneg _))
  have hl : (extra a w:ℝ) ≤ a*w := Nat.floor_le (by positivity)
  have hh : (pieces a D w:ℝ) ≤ (a^2/(100*D))*w := Nat.floor_le (by positivity)
  have hi : 2*(a^2/(100*D)) ≤ a := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith
  apply Nat.le_floor
  push_cast
  linarith [mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α := ℝ) w)]

theorem width_cost (ha : 0 < a) (ha' : a < 1/8) (hw : 0 < w) (hq : (k:ℝ) ≤ a*w) :
    limit a w + k < w := by
  have hh : (limit a w:ℝ) ≤ (1-2*a)*w :=
    Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg _))
  have hp : 0 < a*(w:ℝ) := by positivity
  exact_mod_cast (show (limit a w:ℝ) + k < w by linarith)

theorem error_floor (hx : 32 ≤ x) (hN : 2 ≤ N) (hl : (Frag.rounds N:ℝ)*2^25 ≤ x)
    (hj : x ≤ J) (ht : (t:ℝ) ≤ J*x^13) :
    (Frag.rounds N + 1 : ℝ)*Frag.tiny (2*J) + Frag.cut N (2*(2*J)) +
      Frag.cut N (13*(2*J)) < (1-(x^48)⁻¹)^t / 10 := by
  let v := ⌊x^14⌋₊
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hv : (v:ℝ) ≤ x^14 := Nat.floor_le (by positivity)
  have he : x^13 ≤ (v:ℝ) := by
    have hh : x^14 < v+ (1:ℝ) := Nat.lt_floor_add_one _
    have hi := one_le_pow₀ (n := 13) hx1
    nlinarith only [hh,hi,mul_le_mul_of_nonneg_right hx (show 0 ≤ x^13 by positivity)]
  have he' : t ≤ J*v := by
    exact_mod_cast ht.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
  have hv' : 2*(v:ℝ)*(x^48)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv,div_le_one (by positivity)]
    calc
      _ ≤ x*x^14 := mul_le_mul (by linarith) hv (by positivity) hx0.le
      _ = x^15 := by ring
      _ ≤ _ := pow_le_pow_right₀ hx1 (by decide)
  have hh := Matching.avoid_floor (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hx1))
    hv' he'
  have h1 := Matching.tiny_cut (j := 2*(2*J)) (i := 2*J) hN (by omega)
  have h2 := Matching.tiny_cut (j := 13*(2*J)) (i := 2*J) hN (by omega)
  have hu : 10*((Frag.rounds N:ℝ)+3) < 2^J := by
    have hl1 : (1:ℝ) ≤ Frag.rounds N := by
      exact_mod_cast (show 1 ≤ Frag.rounds N from Nat.succ_pos _)
    have hpow : (J:ℝ)+1 ≤ 2^J := by exact_mod_cast Frag.plus_one_le_two_pow J
    linarith
  have he : ((Frag.rounds N:ℝ)+3)*Frag.tiny (2*J) < Frag.tiny J/10 := by
    rw [two_mul,Frag.tiny_add]
    have h3 : 10*((Frag.rounds N:ℝ)+3)*Frag.tiny J < 1 := by
      rwa [Frag.tiny,← div_eq_mul_inv,div_lt_one (by positivity)]
    nlinarith [mul_lt_mul_of_pos_right h3 (Frag.tiny_pos J)]
  linarith

theorem large_pieces (hx : 32 ≤ x) (hc : 2 ≤ x*(a^2/(100*D)))
    (hw : x^4 < (w:ℝ)) (ht : (t:ℝ) ≤ w*x^12) :
    x ≤ pieces a D w ∧ (t:ℝ) ≤ pieces a D w*x^13 := by
  have hx1 : 1 ≤ x := by linarith
  have he := Nat.lt_floor_add_one (a^2/(100*D)*w)
  change _ < (pieces a D w:ℝ)+1 at he
  have hh : x^2 ≤ w := (pow_le_pow_right₀ hx1 (by decide : 2 ≤ 4)).trans hw.le
  have hi : (w:ℝ) ≤ (pieces a D w:ℝ)*x := by
    nlinarith only [hh,mul_le_mul_of_nonneg_right hx (show 0 ≤ x by linarith),hx,
      mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) w),
      mul_lt_mul_of_pos_left he (by linarith : 0 < x)]
  constructor
  · exact le_of_mul_le_mul_right (by nlinarith) (by linarith : 0 < x)
  · exact ht.trans ((mul_le_mul_of_nonneg_right hi (by positivity)).trans_eq (by ring))

theorem power_scale (hm : 1 < m) (he : x = m^(a/192)) (i : ℕ) {y : ℝ}
    (hy : a/192*i = y) : m^y = x^i := by
  rw [← hy,rpow_mul_natCast (by linarith),he]

theorem index_rows {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    [Nonempty M] (S : (I → M) → Prop) (f : (I → M) → ℝ)
    (hm : 1 < m) (hm' : (Fintype.card M : ℝ) = m)
    (ha : 0 < a) (ha' : a < 1/8) (hw : 0 < w)
    (hD : 1 ≤ D) (hN : 2 ≤ N) (hn : (N:ℝ) ≤ m^D)
    (hn' : Fintype.card (I × M) ≤ N)
    (he : x = m^(a/192)) (hx : 32 ≤ x) (hl : (Frag.rounds N:ℝ)*2^25 ≤ x)
    (hc : 2 ≤ x*(a^2/(100*D))) (ht : (t:ℝ) ≤ w*x^12) :
    Frag.mass (Law.uniform (I → M)).wt (Frag.exceptional Frag.pointers
      (Law.uniform (I → M)).wt f S (x^48)⁻¹ (m^(2*a)) t (limit a w)) ≤ loss m a w := by
  have hp : 0 < m := by linarith
  have hcap : Frag.Cap m (Law.uniform (I → M)).wt Frag.pointers := by
    rw [← hm']
    exact Frag.pointer_cap
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hu := initial_budget hm ha ha' hw
  have hb : m^(3*a) ≤ m := (rpow_le_rpow_of_exponent_le hm.le
    (by linarith : 3*a ≤ 1)).trans_eq (rpow_one _)
  have hlo : 0 < loss m a w := by unfold loss; positivity
  have ha0 := power_scale hm he 384 (y := 2*a) (by push_cast; ring)
  have ha1 := power_scale hm he 576 (y := 3*a) (by push_cast; ring)
  have hh := piece_cost ha ha' hD w
  by_cases hw' : x^4 < (w:ℝ)
  · obtain ⟨hj,hj'⟩ := large_pieces hx hc hw' ht
    have hq : (Frag.rounds N:ℝ)*2^24 ≤ (x^48)⁻¹ * m^(3*a) := by
      rw [ha1,inv_mul_eq_div,le_div_iff₀ (by positivity)]
      calc
        _ ≤ x*x^48 := mul_le_mul_of_nonneg_right
          (by linarith [Nat.cast_nonneg (α := ℝ) (Frag.rounds N)]) (by positivity)
        _ = x^49 := by ring
        _ ≤ _ := pow_le_pow_right₀ hx1 (by decide)
    exact Frag.prepare_rows hcap S f hN hn' (by positivity)
      (rpow_le_rpow_of_exponent_le hm.le (by linarith)) hb hq
      (inv_le_one_of_one_le₀ (one_le_pow₀ hx1)) hlo hu (more_budget hm ha hD hN hn w)
      hh (error_floor hx hN hl hj hj')
  · have hs : m^(2*a)+(t:ℝ) ≤ m^(3*a) := by
      rw [ha0,ha1]
      have h16 : (t:ℝ) ≤ x^16 := ht.trans
        ((mul_le_mul_of_nonneg_right (le_of_not_gt hw') (by positivity)).trans_eq (by ring))
      have ht' := h16.trans (pow_le_pow_right₀ hx1 (show 16 ≤ 384 by decide))
      apply le_trans _ (pow_le_pow_right₀ hx1 (by decide : 385 ≤ 576))
      rw [pow_succ x 384]
      linarith [mul_le_mul_of_nonneg_left hx (show 0 ≤ x^384 by positivity),
        show 0 ≤ x^384 by positivity]
    exact Frag.prepare_small hcap S f (by positivity) hs hb hlo
      (show Frag.Budget m (m^(3*a)) (loss m a w) (limit a w) from by
        unfold Frag.Budget at hu ⊢
        exact hu.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
          ((one_le_div (by positivity)).mpr hb) (by omega)) hlo.le)) _

end Comparison.Lifting
