import MatchScale

/-! Selection of the finite matching parameters uniformly over the whole
range of spread R. The auxiliary power is chosen using only c and δ. -/
noncomputable section
namespace Comparison.Matching
open Finset Filter Real Frag
open scoped Classical
variable {x J k M b D N : ℕ} {R δ c z α : ℝ}

theorem log_cost (ha : 0 < α) (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, K * rounds n ≤ ⌊(n:ℝ)^α⌋₊ := by
  let C := (K:ℝ) * (1 + 1/log 2) + 1
  have hh := log_pos (by norm_num : (1:ℝ) < 2)
  have hc : 0 < C := by unfold C; positivity
  have h := (isLittleO_log_rpow_atTop ha).def (inv_pos.mpr hc)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_ge_atTop 1,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)]
    with n hn hn' hln
  change 1 ≤ log (n:ℝ) at hln
  have hnp : (0:ℝ) < n := by exact_mod_cast hn'
  rw [Real.norm_of_nonneg (by linarith : 0 ≤ log (n:ℝ)),
    Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)^α),← div_eq_inv_mul,le_div_iff₀ hc] at hn
  have hr := rounds_logb (N := n) hn'
  rw [Real.logb,log_mul (by norm_num) hnp.ne',add_div,div_self hh.ne'] at hr
  apply Nat.le_floor
  rw [Nat.cast_mul]
  refine le_trans (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg K)) (le_trans ?_ hn)
  unfold C
  have hi := mul_le_mul_of_nonneg_left hln (Nat.cast_nonneg (α := ℝ) K)
  rw [div_eq_mul_inv,one_div]
  linarith

theorem rounds_sq (hn : 2 ≤ N) (hb : 2 ≤ b) (hb' : b ≤ N) :
    rounds ((N*b)^2) ≤ 4*rounds N := by
  have hn0 : 0 < N := by omega
  have hb0 : 0 < b := by omega
  have hp : 0 < (N*b)^2 := by positivity
  have hh : (N*b)^2 < 2^(4*rounds N) := by
    calc
      _ ≤ (N*N)^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left N hb') _
      _ = N^4 := by ring
      _ < (2^rounds N)^4 := Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) N)
        (by decide)
      _ = _ := by rw [← pow_mul,mul_comm]
  exact Nat.succ_le_of_lt (lt_of_not_ge fun h =>
    not_le.mpr hh ((Nat.pow_le_pow_right (by decide : 0 < 2) h).trans
      (Nat.pow_log_le_self _ hp.ne')))

theorem scale_room (ha : 0 < α) (hb : 2 ≤ b) (D : ℕ) :
    ∀ᶠ N : ℕ in atTop, let x := ⌊(N:ℝ)^α⌋₊; let M := (N*b)^2
    2 ≤ N ∧ 32 ≤ x ∧ rounds M * 2^24 ≤ x ∧ 2 + D*(1+4*rounds M) ≤ x := by
  filter_upwards [log_cost ha (2^28+32+20*D),eventually_ge_atTop b] with N h hN
  have hn := hb.trans hN
  have hh := rounds_sq hn hb hN
  have h1 : 1 ≤ rounds N := Nat.succ_pos _
  dsimp only
  constructor
  · exact hn
  have hi : 0 ≤ D*rounds N := Nat.zero_le _
  have hx := Nat.mul_le_mul_left D h1
  have hl := Nat.mul_le_mul_left D hh
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem scale_power (ha : α = c*δ/100) (hc : 0 < c) (hd : 0 < δ)
    (hd' : δ ≤ 1/2) (hn : 2 ≤ N) (hx : x = ⌊(N:ℝ)^α⌋₊)
    (hx' : 32 ≤ x) (hR : (N:ℝ)^c ≤ R) :
    let J := ⌈R^(1-δ)⌉₊
    let k : ℕ := 8*J*x^24
    x^2 ≤ J ∧ (k:ℝ)*x^40 ≤ R ∧ 2*((x:ℝ)^2)⁻¹ ≤ (N:ℝ)^(-α) := by
  let J := ⌈R^(1-δ)⌉₊
  have hp : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hr := (one_le_rpow hp hc.le).trans hR
  have hx0 : (32:ℝ) ≤ x := by exact_mod_cast hx'
  have hx1 : (1:ℝ) ≤ x := by linarith
  have hx2 : (x:ℝ) ≤ (N:ℝ)^α := hx.symm ▸ Nat.floor_le (by positivity)
  have hpow : (x:ℝ)^100 ≤ R^δ := by
    calc
      _ ≤ ((N:ℝ)^α)^100 := pow_le_pow_left₀ (by positivity) hx2 _
      _ = ((N:ℝ)^c)^δ := by
        rw [← rpow_mul_natCast (by positivity),← rpow_mul (by positivity),ha]
        norm_num
      _ ≤ _ := rpow_le_rpow (by positivity) hR hd.le
  have hj : R^(1-δ) ≤ (J:ℝ) := Nat.le_ceil _
  have hp' : 0 < R := by linarith
  have hj' : (J:ℝ) ≤ 2*R^(1-δ) := by
    have h1 := one_le_rpow hr (by linarith : 0 ≤ 1-δ)
    have h2 : (J:ℝ) < R^(1-δ)+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  refine ⟨?_,?_,?_⟩
  · have hh := (pow_le_pow_right₀ hx1 (by decide : 2 ≤ 100)).trans hpow
    exact_mod_cast (hh.trans (rpow_le_rpow_of_exponent_le hr (by linarith : δ ≤ 1-δ))).trans hj
  · have hmx : 16*(x:ℝ)^64 ≤ R^δ := by
      calc
        _ ≤ (x:ℝ)*x^64 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (x:ℝ)^65 := by ring
        _ ≤ _ := (pow_le_pow_right₀ hx1 (by decide : 65 ≤ 100)).trans hpow
    push_cast
    calc
      _ = ((J:ℝ)/2) * (16*(x:ℝ)^64) := by unfold J; ring
      _ ≤ R^(1-δ) * R^δ := mul_le_mul (by linarith) hmx (by positivity) (by positivity)
      _ = _ := by rw [← rpow_add hp',sub_add_cancel,rpow_one]
  · have hn' : 0 < (N:ℝ) := by linarith
    have hl := Nat.lt_floor_add_one ((N:ℝ)^α)
    rw [← hx] at hl
    rw [rpow_neg hn'.le,← one_div ((N:ℝ)^α),← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

theorem size_transfer {s : ℕ} (hh : 1/100 < (s:ℝ)*tiny k)
    {w : ℝ} (h : w+7 ≤ k) : (2:ℝ)^w ≤ s := by
  have ha := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) h
  rw [rpow_add (by norm_num),rpow_natCast,
      show (2:ℝ)^(7:ℝ) = 128 by norm_num] at ha
  rw [tiny,← div_eq_mul_inv,lt_div_iff₀ (by positivity)] at hh
  linarith [show 0 ≤ (2:ℝ)^w by positivity]

def AllSupply :=
  ∀ (b : ℕ), 2 ≤ b → ∀ α : ℝ, 0 < α → ∃ z, 0 < z ∧ z < (b:ℝ) ∧
    ∀ᶠ N : ℕ in atTop, ∀ (V B : Type) [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
      [Nonempty B], Fintype.card V = N → Fintype.card B = b →
      ∀ o : B, ∀ p : ℝ, 0 < p → p ≤ 1/2 → 2*p ≤ (N:ℝ)^(-α) → Supply V B o p z

theorem matching_from_supply (hs : AllSupply) : TriangleMatching := by
  intro b hb c δ hc hd hd'
  let d := min δ (1/2)
  have hd0 : 0 < d := lt_min hd (by norm_num)
  let α := c*d/100
  have ha : 0 < α := by unfold α; positivity
  obtain ⟨z,hz,hz',hs'⟩ := hs b hb α ha
  obtain ⟨D,hD⟩ := pow_unbounded_of_one_lt 2 ((one_lt_div hz).mpr hz')
  filter_upwards [hs',scale_room ha hb D] with N hN room
  let x := ⌊(N:ℝ)^α⌋₊
  let M := (N*b)^2
  obtain ⟨hn,hx,hlog,hlog'⟩ := room
  change 32 ≤ x at hx
  intro R hR hR' V E X B L _ _ _ _ _ _ _ _ _ hv hb' G row lawX o Y he hc' hy Dg
  let J := ⌈R^(1-d)⌉₊
  let k := 8*J*x^24
  obtain ⟨hJ,hr,hp⟩ := scale_power (x := x) (α := α) rfl hc hd0 (min_le_right _ _) hn rfl hx hR
  change x^2 ≤ J at hJ
  change (k:ℝ)*x^40 ≤ R at hr
  have hx0 : 0 < x := by omega
  have hp' : ((x:ℝ)^2)⁻¹ ≤ 1/2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 2 ≤ x^2 by nlinarith))
  have hsupply := hN V B hv hb' o _ (by positivity) hp' hp
  have hm : N^2 ≤ M := Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (by omega)) _
  have hm' : Fintype.card E ≤ M := by
    have hi := card_interior G univ
    have h0 : interior G univ = univ := by ext; simp [interior]
    rw [h0,card_univ,card_univ,hv] at hi
    exact hi.trans hm
  have hn2 : 2 ≤ M := by nlinarith
  have hnb : Fintype.card (V × B) ≤ M := by
    rw [Fintype.card_prod,hv,hb']
    exact Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _
  have hkn : k ≤ M := by
    have ht : (1:ℝ) ≤ x := by exact_mod_cast hx0
    have hh := (le_mul_of_one_le_right (Nat.cast_nonneg k) (one_le_pow₀ (n := 40) ht)).trans
      (hr.trans hR')
    exact le_trans (by exact_mod_cast hh : k ≤ N^2) hm
  have inputs := scaled_inputs he (cap_of_mass lawX.nn hc') hx hJ (by rfl : k = 8*J*x^24)
    hm' hn2 hnb hlog hlog' hr hkn hz (by rwa [hb']) (by rw [hb']; exact hD.le) hsupply
  apply size_transfer (finite_matching inputs hy Dg)
  have hr1 : 1 ≤ R := (one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) hc.le).trans hR
  have hh : R^(1-δ) ≤ (J:ℝ) := (rpow_le_rpow_of_exponent_le hr1
    (sub_le_sub_left (min_le_left δ (1/2)) 1)).trans (Nat.le_ceil _)
  have h8 : 8*J ≤ k := Nat.le_mul_of_pos_right _ (by positivity)
  have hj : J+7 ≤ k := by nlinarith
  exact le_trans (add_le_add_right hh 7) (by exact_mod_cast hj)

end Comparison.Matching
