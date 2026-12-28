import RowDag

/-! Row protection at the original matching parameters. We allow t up
to k times a fixed small power of R, which absorbs any fixed multiple
of k log N. The sample is restricted by erasing the forbidden positions. -/
noncomputable section
namespace Comparison.Lifting
open Depth Frag Real Filter
open scoped Classical
variable {z D a R q δ α : ℝ} {M k t L : ℕ}

theorem match_length (hz : 128 ≤ z) (hk : z^4 ≤ k)
    (ht : (t:ℝ) ≤ k*z^2) (hq : 0 ≤ q) (hkq : q*k*z^6 ≤ 1) :
    z ≤ (⌈(k:ℝ)/z⌉₊:ℝ) ∧ 16*q*↑(t^2) ≤ (⌈(k:ℝ)/z⌉₊:ℝ) ∧
    (⌈(k:ℝ)/z⌉₊:ℝ)*z ≤ 2*k := by
  have hp : 0 < z := by linarith
  have h1 : z ≤ (k:ℝ) := le_trans
    (by simpa using pow_le_pow_right₀ (by linarith : 1 ≤ z) (show 1 ≤ 4 by decide)) hk
  have hl := Nat.le_ceil ((k:ℝ)/z)
  have hh := Nat.ceil_lt_add_one (by positivity : 0 ≤ (k:ℝ)/z)
  rw [← sub_lt_iff_lt_add,lt_div_iff₀ hp] at hh
  refine ⟨le_trans ((le_div_iff₀ hp).mpr ?_) hl,le_trans ((le_div_iff₀ hp).mpr ?_) hl,
    by linarith⟩
  · rw [← sq]
    exact (pow_le_pow_right₀ (by linarith : 1 ≤ z) (by decide : 2 ≤ 4)).trans hk
  · push_cast
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) ht 2) (by positivity)) hp.le).trans
    have hh := mul_le_mul_of_nonneg_left (show 16 ≤ z by linarith)
      (by positivity : 0 ≤ q*(k:ℝ)^2*z^5)
    linarith [mul_le_mul_of_nonneg_right hkq (Nat.cast_nonneg (α:=ℝ) k)]

theorem match_budgets (hR : 1 < R) (ha : 0 < a) (hD : 1 ≤ D)
    (hz : 128 ≤ z) (hz' : 4*(1+22*D/a) ≤ z)
    (hL : (L:ℝ)*z ≤ 2*k) (hβ : z ≤ R^a) :
    ⌊(k:ℝ)/logb 2 (R/R^(1-a))⌋₊+L+⌊22*D/a*L⌋₊ ≤ k := by
  have hr := zero_lt_one.trans hR
  have hd : 0 < D := by linarith
  have he : (2:ℝ) ≤ logb 2 (R/R^(1-a)) := by
    rw [show R/R^(1-a) = R^a by
      conv_lhs => lhs; rw [← rpow_one R]
      rw [← rpow_sub hr,show (1:ℝ)-(1-a) = a by ring]]
    rw [logb,le_div_iff₀ (by linarith [log_two])]
    have hh := log_le_log (by norm_num : (0:ℝ) < 2^2) (by linarith : 2^2 ≤ R^a)
    rw [log_pow] at hh
    simpa using hh
  have hpos : 0 < logb 2 (R/R^(1-a)) := by linarith
  have hh := Nat.floor_le (by positivity : 0 ≤ (k:ℝ)/logb 2 (R/R^(1-a)))
  have hh' := hh.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) he)
  have hc := Nat.floor_le (by positivity : 0 ≤ 22*D/a*L)
  rw [← Nat.cast_le (α:=ℝ)]
  push_cast
  linarith [mul_le_mul_of_nonneg_right hz' (Nat.cast_nonneg (α:=ℝ) L)]

theorem kq_small (hR : 1 < R) (_hδ : 0 < δ) (_hδ' : δ < 1)
    (ha : a = δ/20) (hα : 0 < α) (hα' : α ≤ a) (hα'' : 4*α ≤ 1-δ)
    (hz : z = R^α) (hz' : 128 ≤ z)
    (hk : k = ⌈2*R^(1-δ)⌉₊) (hq : q = R^(-1+3*a)) :
    z^4 ≤ k ∧ q*k*z^6 ≤ 1 := by
  have hr := zero_lt_one.trans hR
  have hh : 1 ≤ R^(1-δ) := one_le_rpow hR.le (by linarith)
  have hl : 2*R^(1-δ) ≤ k := hk ▸ Nat.le_ceil _
  have hu : (k:ℝ) ≤ 3*R^(1-δ) := by
    rw [hk]; linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*R^(1-δ))]
  constructor
  · rw [hz,← rpow_mul_natCast hr.le]
    exact (rpow_le_rpow_of_exponent_le hR.le (by push_cast; linarith : α*(↑(4:ℕ):ℝ) ≤ 1-δ)).trans
      (by linarith)
  rw [hq]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by positivity))
    (by positivity : 0 ≤ z^6)).trans
  rw [mul_left_comm, mul_assoc (3:ℝ),hz,← rpow_mul_natCast hr.le,← rpow_add hr,← rpow_add hr]
  have hi : -1+3*a + (1-δ)+α*(↑(6:ℕ):ℝ) ≤ -α := by push_cast; linarith
  refine (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hR.le hi) (by norm_num : (0:ℝ) ≤ 3)).trans ?_
  rw [rpow_neg hr.le,← hz,← div_eq_mul_inv,div_le_one (by linarith)]
  linarith


theorem matching_rows (hd : 1 ≤ D) (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ α : ℝ, 0 < α ∧ ∀ᶠ R : ℝ in atTop, ∀ {V X : Type} [Fintype V] [DecidableEq V]
      [Fintype X] (μ : Law X) (row : X → Finset V), Cap R μ.wt row →
      ∀ M : ℕ, R ≤ M → (M:ℝ) ≤ R^D → Fintype.card V ≤ M →
      let k := ⌈2*R^(1-δ)⌉₊
      let a := δ/20
      ∀ t : ℕ, (t:ℝ) ≤ k*(R^α)^2 →
      ∀ (S : X → Prop) (f : X → ℝ),
        mass μ.wt (exceptional row μ.wt f S (R^(-1+3*a)) (R^(1-2*a)) (t^2) k) ≤
          (2:ℝ)^(-(k:ℝ)) := by
  let a := δ/20
  let α := min a ((1-δ)/4)
  have ha : 0 < a := by unfold a; positivity
  have ha' : a < 1/20 := by unfold a; linarith
  have hα : 0 < α := lt_min ha (by linarith)
  have hα' : α ≤ a := min_le_left _ _
  have hα'' : 4*α ≤ 1-δ := by linarith [show α ≤ (1-δ)/4 from min_le_right _ _]
  refine ⟨α,hα,?_⟩
  filter_upwards [space_uniform hd hα (by norm_num : (0:ℝ) < 1/16) le_rfl,
    (tendsto_rpow_atTop hα).eventually (eventually_ge_atTop (4*(1+22*D/a))),
    (tendsto_rpow_atTop hα).eventually (eventually_ge_atTop 128),eventually_gt_atTop 1]
    with R hs hz hz' hR V X _ _ _ μ row hc M hRM hM hv
  let k := ⌈2*R^(1-δ)⌉₊
  let z := R^α
  let L := ⌈(k:ℝ)/z⌉₊
  let q := R^(-1+3*a)
  have hpos := zero_lt_one.trans hR
  have hq : 0 < q := by unfold q; positivity
  have hq' : q ≤ 1/2 := by
    refine le_trans (rpow_le_rpow_of_exponent_le hR.le
      (by linarith : -1+3*a ≤ -α)) ?_
    rw [rpow_neg hpos.le,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hroom := hs M hRM hM
  dsimp only
  intro t ht S f
  obtain ⟨hk,hkq⟩ := kq_small hR hδ hδ' (show a = δ/20 from rfl) hα hα' hα''
    (show z = R^α from rfl) hz' (show k = _ from rfl) (show q = _ from rfl)
  obtain ⟨hl,hl',hl''⟩ := match_length hz' hk ht hq.le hkq
  have hlog : 64*((rounds M:ℝ)+3) ≤ (L:ℝ) := by
    have hh : (1:ℝ) ≤ rounds M := by exact_mod_cast (show 1 ≤ rounds M from Nat.succ_pos _)
    exact le_trans (by linarith [hroom.hr] : 64*((rounds M:ℝ)+3) ≤ R^α) hl
  have hr : R^(1-a) < R := (rpow_lt_rpow_of_exponent_lt hR
    (by linarith : 1-a < 1)).trans_eq (rpow_one _)
  have hb : (rounds M:ℝ)*2^24 ≤ q*R^(1-a) := by
    unfold q
    rw [← rpow_add hpos]
    refine le_trans (by linarith [hroom.hr,Nat.cast_nonneg (α:=ℝ) (rounds M)] :
      (rounds M:ℝ)*2^24 ≤ R^α) (rpow_le_rpow_of_exponent_le hR.le (by linarith))
  refine prepare_rows hc S f hroom.hn hv (by positivity)
    (rpow_le_rpow_of_exponent_le hR.le (by linarith : 1-2*a ≤ 1-a)) hr.le hb
    (by linarith) (by positivity) (row_old hpos (by positivity) hr k)
    (row_new hR ha hM hroom.hn L (by positivity) (by positivity) ?_)
    (match_budgets hR ha hd hz' hz hl'' (rpow_le_rpow_of_exponent_le hR.le hα'))
    (row_error hroom.hn hq.le hq' hl' hlog)
  rw [← rpow_sub hpos,show 1-a-(1-2*a) = a by ring]
end Comparison.Lifting
