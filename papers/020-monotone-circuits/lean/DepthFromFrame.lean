import DepthLevels

/-! Both lifting interfaces from the common mask frame. -/
noncomputable section
namespace Comparison.Depth
open Finset Frag Real Lifting
open scoped Classical
variable {V M B : Type} [Fintype V] [DecidableEq V] [Fintype M] [Fintype B]
    [Nonempty B] {D x m a ν ξ : ℝ} {K H N k w : ℕ}

theorem scale_of_frame (hf : Frame V B N K m a ξ ν)
    (hm : 1 < m) (hm' : (Fintype.card M : ℝ) = m)
    (hN : 2 ≤ N) (hn : Fintype.card V ≤ N)
    (hnm : (N:ℝ) ≤ m^D) (ha : 0 < a) (ha' : a < 1/8)
    (hξ : 0 < ξ) (hν : ν < a/192)
    (hx : x = m^(a/192)) (hxl : 128 ≤ x)
    (hK : (K:ℝ) + H ≤ x) (hlog : log N ≤ x) (hlogm : log m ≤ x)
    (hk : (k:ℝ)+1 ≤ x) (hk' : D ≤ a/192*12*k)
    (hr : 2 ≤ m^(a/((k:ℝ)+1))) (hH : D*100 ≤ a/((k:ℝ)+1)*H) (hH' : 0 < H) :
    Scale V M B N k x (m^(-ξ)) (m^a) (Fintype.card B/exp (m^(-ν)))
      ((1-3*a)*log m) (rowLevel m a k) (colLevel (Fintype.card B) x k) := by
  have hp := zero_lt_one.trans hm
  have hxp : 0 < x := by linarith
  have h1 : 1 ≤ x := by linarith
  have hb : (0:ℝ) < Fintype.card B := by positivity
  have hρ : m^(-ξ) < 1 := by
    rw [rpow_neg hp.le]
    exact inv_lt_one_of_one_lt₀ (one_lt_rpow hm hξ)
  have ht := mul_nonneg (by linarith : 0 ≤ 1-3*a) (log_nonneg hm.le)
  have ht' := (mul_le_of_le_one_left (log_nonneg hm.le) (by linarith : 1-3*a ≤ 1)).trans hlogm
  have hcol := col_bounds hb hm hx hν h1 hk
  refine ⟨by linarith,hN,hn,?_,by positivity,hρ,by positivity,by positivity,ht,
    fun i _ => (one_le_rpow hm.le ha.le).trans (row_ge hm ha k i),?_,
    fun i _ => row_mono hm ha k (Nat.le_succ i),fun i _ => row_small hm ha hx hxl hr i,
    fun i _ => hcol i,?_⟩
  · rw [hx,← rpow_mul_natCast hp.le,← rpow_mul_natCast hp.le]
    exact hnm.trans (rpow_le_rpow_of_exponent_le hm.le (by push_cast; exact hk'))
  · intro i hi
    rw [hm']
    refine (row_mono hm ha k hi).trans ?_
    rw [row_top]
    exact (rpow_le_rpow_of_exponent_le hm.le (by linarith : 2*a ≤ 1)).trans_eq (rpow_one _)
  intro i hi t hts htN
  have hts' : m^(a/2) ≤ t := (power_scale hm hx 96 (by push_cast; ring)).le.trans hts
  obtain ⟨L,n,hs,hn',hl,_⟩ := hf.plans _ _ (row_ge hm ha k (i+1))
    (hcol (i+1)).1 (hcol (i+1)).2 _ hts' htN
  rw [show -3*a/8 = -(3*a/8) by ring,rpow_neg hp.le,
    power_scale hm hx 72 (by push_cast; ring)] at hl
  exact ⟨L,n,H*L,hs,row_budget hm ha hnm hN hH _ _,
    bills hxl hN hlog hts hs.pos (Nat.le_mul_of_pos_left _ hH') (qbill hxl hK hn' hl)
      ht ht' (col_unit hb h1 hi) (col_ratio hb h1 hi)⟩


lemma charge_round (hx : 2 ≤ x) (w : ℕ) :
    (∀ l : ℕ, (l:ℝ) ≤ colWidth w x / x^24 → l ≤ switchWidth w x) ∧
    2 * colWidth w x ≤ fixedWidth w x := by
  have hp : 0 < x := by linarith
  have h1 : 1 ≤ x := by linarith
  have hf : (colWidth w x:ℝ) ≤ w*x^8 := Nat.floor_le (by positivity)
  constructor
  · intro l hl
    apply Nat.le_floor
    refine hl.trans ((div_le_div_of_nonneg_right hf (by positivity)).trans ?_)
    rw [show (w:ℝ)*x^8/x^24 = w/x^16 by field_simp; ring]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg w) (by positivity)
      (pow_le_pow_right₀ h1 (by decide))
  apply Nat.le_floor
  push_cast
  have hh : 2*x^8 ≤ x^12 :=
    (mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ x^8)).trans
      ((show x*x^8 = x^9 by ring).le.trans (pow_le_pow_right₀ h1 (by decide)))
  linarith only [hf,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) w)]

theorem Scale.transport {I : Type} [Fintype I] [DecidableEq I] [DecidableEq M]
    [Nonempty M] [DecidableEq B] {G ρ τ : ℝ} (hk : 0 < k)
    (s : Scale (I × M) M B N k x ρ (m^a) G τ
      (rowLevel m a k) (colLevel (Fintype.card B) x k)) :
    Restore I M B (m^(2*a)) (m^a) G ρ τ (x^24)⁻¹ (debit x) ∧
    ∀ w : ℕ, Switch I M B (m^(2*a)) (m^a) (Fintype.card B/(1+(x^6)⁻¹)) G ρ
      (colWidth w x) (switchWidth w x) (fixedWidth w x) := by
  rw [← row_top m a k,← col_top (Fintype.card B) x k]
  exact ⟨s.restore,fun w => s.switch hk (charge_round s.big w).1 (charge_round s.big w).2⟩

end Comparison.Depth
