import FragTests
import FragMaskPost
import FragMoving

/-! Uniform shattering under the weak matching hypothesis. This proof
pads the agreement law only for small matchings. The cost of the padding
is uniform over all words and tends to zero. -/
noncomputable section
namespace Frag
open Comparison Comparison.Depth Filter
open Real (log exp)
variable {d ρ δ ω ε m : ℝ}

lemma padded_rate (hm : 1 < m) (hδ : 0 < δ)
    (hy : (2/log 2)*m^δ ≤ m^ρ) : weakRate m δ ≤ Slow.d (m^ρ) := by
  have hp : 0 < m := by linarith
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hl : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have he : 2*m^δ ≤ log 2*m^ρ := by
    rw [div_mul_eq_mul_div,div_le_iff₀ h2] at hy
    linarith
  have hδ' := Real.one_le_rpow hm.le hδ.le
  let x := log 2/m^δ
  have hx : 0 < x := by unfold x; positivity
  have hx' : x ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hy' : 2 ≤ x*m^ρ := by
    rw [show x = log 2/m^δ from rfl,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact he
  rw [weakRate,Real.rpow_neg hp.le,neg_mul,← div_eq_mul_inv,Real.exp_neg,← one_div]
  refine (one_div_le_one_div_of_le (by positivity : 0 < x+1)
    (Real.add_one_le_exp x)).trans ?_
  unfold Slow.d
  rw [div_le_iff₀ (by positivity)]
  have h : 1/m^ρ * (x+1) ≤ x := by
    rw [one_div,inv_mul_eq_div,div_le_iff₀ (by positivity)]
    linarith
  linarith

lemma padding_loss (hm : 1 < m) (hδ : 0 < δ) (hρ : 0 < ρ) (hε : 0 < ε)
    (hy : (4/ε)*m^δ ≤ m^ρ) : 1-(Slow.d (m^ρ))^⌈m^δ⌉₊ ≤ ε/2 := by
  have hp : 0 < m := by linarith
  have hδ' := Real.one_le_rpow hm.le hδ.le
  have hρ' := Real.one_le_rpow hm.le hρ.le
  have ht := Nat.ceil_lt_add_one (zero_le_one.trans hδ')
  rw [div_mul_eq_mul_div,div_le_iff₀ hε] at hy
  have hh : (⌈m^δ⌉₊:ℝ) * (1/m^ρ) ≤ ε/2 := by
    rw [one_div,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    linarith
  have hh' : -2 ≤ -(1/m^ρ) := by
    linarith [(div_le_one (by positivity : 0 < m^ρ)).mpr hρ']
  have hs := one_add_mul_le_pow hh' ⌈m^δ⌉₊
  unfold Slow.d
  rw [sub_eq_add_neg 1 (1/_)]
  linarith

theorem weak_uniform (hd : 0 < d) (hω : 0 < ω) : WeakUniform d ω := by
  let s := (ω/2)/d
  have hs : 0 < s := by unfold s; positivity
  have he : d*s = ω/2 := mul_div_cancel₀ _ hd.ne'
  obtain ⟨u,hu⟩ := exists_nat_gt (2/s)
  have hu' : 0 < u := by exact_mod_cast (show (0:ℝ) < 2/s by positivity).trans hu
  let b := 1-s*(u+1:ℝ)+1
  have hb : b < 0 := by unfold b; linarith [(div_lt_iff₀ hs).mp hu]
  obtain ⟨ρ,hρ,hsrc⟩ := Slow.moving_upper hu' hs (by norm_num : (0:ℝ) < 1)
  have hdρ := mul_pos hd hρ
  refine ⟨u,d*ρ,hu',hdρ,?_⟩
  intro δ hδ hδ' ε hε
  have hh : ∀ᶠ N : ℝ in atTop, N^b ≤ ε/2 := by
    have hh := (tendsto_rpow_neg_atTop (neg_pos.mpr hb)).eventually
      (gt_mem_nhds (show (0:ℝ) < ε/2 by positivity))
    simpa using hh.mono (fun _ h => le_of_lt h)
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop hd).eventually hsrc,(tendsto_rpow_atTop hd).eventually hh,
    Sparse.absorb_power hδ' (2/log 2),Sparse.absorb_power hδ' (4/ε)] with
    m hm hmv hε' hy hz
  have hp : 0 < m := by linarith
  have hp' : 0 < m^d := by positivity
  have ha := padded_rate hm hδ hy
  have he' := padding_loss hm hδ hdρ hε hz
  rw [Real.rpow_mul hp.le] at ha he'
  have hmv' : 1 ≤ m^d := Real.one_le_rpow hm.le hd.le
  have hq : (m^d)^(-s) = m^(-(ω/2)) := by rw [← Real.rpow_mul hp.le,mul_neg,he]
  intro V B _ _ _ _ _ hV hB p hp0 hp1 T Q hw
  have hpq : p ≤ (m^d)^(-s)/Fintype.card B := by
    rw [hq,le_div_iff₀ (by positivity)]
    refine (mul_le_mul hp1 hB (by positivity) (by positivity)).trans (le_of_eq ?_)
    rw [← Real.rpow_add hp]
    congr 1; ring
  have hd' : Slow.d ((m^d)^ρ) ≤ 1 := sub_le_self _ (by positivity)
  have h := weak_shatter hw (Real.exp_pos _).le ha hd' hp0
    (Real.rpow_pos_of_pos hp' (-s))
    (Real.rpow_le_one_of_one_le_of_nonpos hmv' (by linarith)) hpq
    (fun μ hμ => hmv V hV hμ)
  exact h.trans ((add_le_add hε' he').trans (by linarith))

end Frag
