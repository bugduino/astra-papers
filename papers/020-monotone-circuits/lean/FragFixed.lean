import FragWeak

/-! The fixed-alphabet version of the simultaneous posterior test.
The allowed projection deficit is a positive constant, independent of m.
This strengthens the vanishing-deficit form used for growing alphabets. -/
noncomputable section
namespace Frag
open Comparison Finset Filter Real
variable {b u j : ℕ} {m δ d ξ : ℝ}

def allowance (b u : ℕ) := (1/(b:ℝ))^u/(4*u)

lemma fixed_count (hm : 1 < m) (hb : 2 ≤ b) (hu : 0 < u)
    (hj : ⌈m^δ⌉₊ ≤ j) (hlarge : 8/((1/(b:ℝ))^u) ≤ m^δ) :
    4*((b:ℝ)/(b/exp (allowance b u)))^(u*j) *
      (1-(1/(b:ℝ))^u)^j ≤ (weakRate m δ)^j := by
  have hp : 0 < m := by linarith
  have hb' : (1:ℝ) < b := by exact_mod_cast (show 1 < b from hb)
  have hb0 : (0:ℝ) < b := by linarith
  have hu' : (0:ℝ) < u := by positivity
  have hq : (1/(b:ℝ))^u < 1 := pow_lt_one₀ (by positivity)
    ((div_lt_one hb0).mpr hb') hu.ne'
  have ht := sub_pos.mpr hq
  have hsize : m^δ ≤ j := (Nat.le_ceil _).trans (by exact_mod_cast hj)
  have hj' : 1 ≤ (j:ℝ)*m^(-δ) := by
    rw [rpow_neg hp.le,← div_eq_mul_inv,one_le_div (by positivity)]
    exact hsize
  have hx : 8*m^(-δ) ≤ (1/(b:ℝ))^u := by
    rw [rpow_neg hp.le,← div_eq_mul_inv,div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ (by positivity)).mp hlarge
  have ha : (u:ℝ)*allowance b u = (1/(b:ℝ))^u/4 := by
    unfold allowance; field_simp; ring
  have hh : (u:ℝ)*allowance b u + log (1-(1/(b:ℝ))^u) + 3*m^(-δ) ≤
      -(log 2)*m^(-δ) := by
    linarith only [ha,hx,show 0 ≤ m^(-δ) by positivity,log_le_sub_one_of_pos ht,
      mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2))
        (by positivity : 0 ≤ m^(-δ))]
  unfold weakRate
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by norm_num) (by positivity),log_pow,log_pow,log_pow,log_exp,
    log_div hb0.ne' (by positivity),log_div hb0.ne' (by positivity),log_exp]
  push_cast
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),
    mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) j)]

theorem fixed_post (hd : 0 < d) (hξ : 0 < ξ) (hb : 2 ≤ b) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℝ in atTop,
      ∀ (V B : Type) [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B],
        Fintype.card B = b → ∀ N : ℕ, b ≤ N → Fintype.card V ≤ N → (N:ℝ) ≤ m^d →
        ∀ p : ℝ, 0 ≤ p → p ≤ m^(-ξ) → ∀ T : Finset V, ∀ P : Law (V → B),
          Local (b / (2:ℝ)^η) P T → fail p (Post N (m^(-ξ)) P T) ≤ ε := by
  obtain ⟨u,δ₀,hu,hδ₀,hw⟩ := weak_uniform hd (half_pos hξ)
  let δ := δ₀/2
  have hδ : 0 < δ := by unfold δ; positivity
  have hb0 : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have ha : 0 < allowance b u := by unfold allowance; positivity
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨allowance b u / log 2,by positivity,?_⟩
  intro ε hε
  filter_upwards [eventually_gt_atTop (1:ℝ),
    hw δ hδ (by unfold δ; linarith) (ε/2) (by positivity),
    (tendsto_rpow_atTop hδ).eventually (eventually_ge_atTop (8/((1/(b:ℝ))^u))),
    (tendsto_rpow_atTop (half_pos (half_pos hξ))).eventually (eventually_ge_atTop (b:ℝ)),
    (tendsto_rpow_atTop (half_pos hξ)).eventually (eventually_ge_atTop (2:ℝ))] with
    m hm h hlarge hb' hξ'
  intro V B _ _ _ _ hB N hn hv hN p hp hp' T P hP
  haveI : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  have hm' : 0 < m := by linarith
  have hr : m^(-ξ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hm.le (by linarith)
  have he : m^(-ξ)*(1-m^(-ξ))+m^(-ξ) ≤ m^(-(ξ/2)) := by
    have hh : 2*m^(-ξ) ≤ m^(-(ξ/2)) := by
      refine (mul_le_mul_of_nonneg_right hξ' (by positivity : 0 ≤ m^(-ξ))).trans ?_
      rw [← rpow_add hm',show ξ/2 + -ξ = -(ξ/2) by ring]
    nlinarith [sq_nonneg (m^(-ξ))]
  have hh := h V B ((Nat.cast_le.mpr hv).trans hN) (by rwa [hB]) _
    (by have := sub_nonneg.mpr hr; positivity) he
  rw [rpow_def_of_pos (by norm_num : (0:ℝ)<2),mul_div_cancel₀ _ hl.ne'] at hP
  have hg : (b:ℝ)/exp (allowance b u) ≤ Fintype.card B := by
    rw [hB]
    exact div_le_self hb0.le (one_le_exp ha.le)
  have hn' : Fintype.card (V × B) ≤ N^2 := by
    rw [Fintype.card_prod,hB,sq]
    exact Nat.mul_le_mul hv hn
  exact (maskpost hP (by positivity) hg (by positivity) hr hp hp' (hb.trans hn) hn'
    (fun j hj => by rw [hB]; exact fixed_count hm hb hu hj hlarge) hh).trans (by linarith)

end Frag
