import MaskPlan

/-! Projection slack versus the probability of avoiding prescribed words.
The matching width is fixed before we choose the alphabet exponent. -/
noncomputable section
namespace Comparison.Lifting
open Depth Frag Real Filter
open scoped Classical
variable {m b δ ν ξ p ε D : ℝ} {u j : ℕ}

theorem avoid_cost (hm : 1 < m) (hb : 1 < b) (hu : 0 < u) (hd : ν ≤ δ)
    (hsmall : (u+4:ℝ)*b^u ≤ m^ν) (hj : ⌈m^δ⌉₊ ≤ j) :
    4*(b/(b/exp (m^(-ν))))^(u*j) * (1-(1/b)^u)^j ≤ (weakRate m δ)^j := by
  have hp : 0 < m := by linarith
  have hb' : 0 < b := by linarith
  have ht : 0 < 1-(1/b)^u :=
    sub_pos.mpr (pow_lt_one₀ (by positivity) (by rw [one_div]; exact inv_lt_one_of_one_lt₀ hb) hu.ne')
  have hj' : m^δ ≤ j := (Nat.le_ceil _).trans (Nat.cast_le.mpr hj)
  have he : 1 ≤ (j:ℝ) * m^(-δ) := by
    rw [rpow_neg hp.le,← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul]
    exact hj'
  have hg : (u+4:ℝ)*m^(-ν) ≤ (1/b)^u := by
    rw [rpow_neg hp.le,← div_eq_mul_inv,one_div,inv_pow,← one_div,
      div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact hsmall
  have hh : m^(-δ) ≤ m^(-ν) := rpow_le_rpow_of_exponent_le hm.le (by linarith)
  have hz : (u:ℝ)*m^(-ν) + 3*m^(-δ) + log (1-(1/b)^u) ≤ -(log 2)*m^(-δ) := by
    linarith [log_le_sub_one_of_pos ht,
      mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2))
        (by positivity : 0 ≤ m^(-δ))]
  unfold weakRate
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by norm_num) (by positivity),log_pow,log_pow,log_pow,log_exp,
    log_div hb'.ne' (by positivity),log_div hb'.ne' (by positivity),log_exp]
  push_cast
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4),
    mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α:=ℝ) j)]

def PostUniform (D ξ : ℝ) :=
  ∃ ν τ : ℝ, 0 < ν ∧ ν < ξ ∧ 0 < τ ∧ τ < ξ ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℝ in atTop,
    ∀ (V B : Type) [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B] [Nonempty B],
      ∀ N : ℕ, Fintype.card V ≤ N → m ≤ N → (N:ℝ) ≤ m^D →
        2 ≤ Fintype.card B → Fintype.card B ≤ m^τ →
        ∀ p : ℝ, 0 ≤ p → p ≤ m^(-ξ) → ∀ T : Finset V, ∀ P : Law (V → B),
        Local (Fintype.card B / exp (m^(-ν))) P T → fail p (Post N (m^(-ξ)) P T) ≤ ε

theorem post_uniform (hξ : 0 < ξ) (hw : WeakUniform D (ξ/2)) :
    PostUniform D ξ := by
  obtain ⟨u,δ₀,hu,hd₀,hweak⟩ := hw
  let δ := δ₀/2
  let ν := min δ ξ / 2
  have hν : 0 < ν := by unfold ν δ; positivity
  have hd : ν ≤ δ := by unfold ν δ; linarith [min_le_left (δ₀/2) ξ]
  have hν' : ν < ξ := by unfold ν; linarith [min_le_right δ ξ]
  let τ := min (ν/2/u) (min (ξ/2/2) 1)
  have hτ : 0 < τ := by unfold τ; positivity
  have hτ' : τ ≤ ξ/2/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hτ1 : τ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hτu : τ*u ≤ ν/2 := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  refine ⟨ν,τ,hν,hν',hτ,by linarith,?_⟩
  intro ε he
  filter_upwards [hweak δ (by unfold δ; linarith) (by unfold δ; linarith) (ε/2)
      (by positivity),eventually_ge_atTop 2,
      (tendsto_rpow_atTop (half_pos hν)).eventually (eventually_ge_atTop (u+4:ℝ)),
      (tendsto_rpow_atTop (half_pos hξ)).eventually (eventually_ge_atTop 2)]
    with m h hm hu' hξ'
  intro V B _ _ _ _ _ N hv hmn hn hb hb' p hp hp' T P hP
  have hp0 : 0 < m := by linarith
  have hm1 : 1 < m := by linarith
  have hr1 : m^(-ξ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hm1.le (by linarith)
  have hN : 2 ≤ N := by exact_mod_cast (show (2:ℝ) ≤ N by linarith)
  have hbn : (Fintype.card B:ℝ) ≤ m :=
    hb'.trans ((rpow_le_rpow_of_exponent_le hm1.le hτ1).trans (rpow_one _).le)
  have hh : Fintype.card (V × B) ≤ N^2 := by
    rw [sq,Fintype.card_prod]
    exact Nat.mul_le_mul hv (by exact_mod_cast hbn.trans hmn)
  have hb1 : (1:ℝ) < Fintype.card B := by exact_mod_cast (show 1 < Fintype.card B from hb)
  have hg : (Fintype.card B:ℝ)/exp (m^(-ν)) ≤ Fintype.card B :=
    div_le_self (by positivity) (one_le_exp (by positivity))
  have hs : (u+4:ℝ)*(Fintype.card B:ℝ)^u ≤ m^ν := by
    apply (mul_le_mul hu' (pow_le_pow_left₀ (by positivity) hb' _) (by positivity) (by positivity)).trans
    rw [← rpow_mul_natCast hp0.le,← rpow_add hp0]
    exact rpow_le_rpow_of_exponent_le hm1.le (by linarith)
  have hh' : m^(-ξ)*(1-m^(-ξ))+m^(-ξ) ≤ m^(-(ξ/2)) := by
    have hr : 2*m^(-ξ) ≤ m^(-(ξ/2)) := by
      apply (mul_le_mul_of_nonneg_right hξ' (by positivity : 0 ≤ m^(-ξ))).trans
      rw [← rpow_add hp0,show ξ/2 + -ξ = -(ξ/2) by ring]
    nlinarith [sq_nonneg (m^(-ξ))]
  have hh'' := h V B ((Nat.cast_le.mpr hv).trans hn)
    (hb'.trans (rpow_le_rpow_of_exponent_le hm1.le hτ')) _ (by
      have := sub_nonneg.mpr hr1; positivity) hh'
  exact (maskpost hP (by positivity) hg (by positivity) hr1 hp hp' hN hh
    (fun _ hj => avoid_cost hm1 hb1 hu hd hs hj) hh'').trans (by linarith)

end Comparison.Lifting
