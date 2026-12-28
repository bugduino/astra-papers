import FragThin

/-! The adaptive partition statement at the rates of Section 6.4.
The allowance of 2u m^(δ/2)(h+1) is rounded down. -/
noncomputable section
namespace Frag
open Comparison Finset Filter Real
variable {u : ℕ} {m h δ ω ξ τ ε : ℝ}

def allowanceCells (u : ℕ) (m δ h : ℝ) :=
  ⌊2*(u:ℝ)*m^(δ/2)*(h+1)⌋₊

lemma allowanceCells_budget (hu : 0 < u) (hm : 1 < m) (hδ : 0 < δ) (hh : 0 ≤ h) :
    2*u*log ((2:ℝ)^h) ≤ m^(-(δ/2))*(allowanceCells u m δ h) := by
  have hp : 0 < m := by linarith
  have hunit := Real.one_le_rpow hm.le (half_pos hδ).le
  have hu' : (1:ℝ) ≤ u := by exact_mod_cast hu
  have hu'' := one_le_mul_of_one_le_of_one_le hu' hunit
  rw [Real.log_rpow (by norm_num : (0:ℝ)<2),Real.rpow_neg hp.le,
    inv_mul_eq_div,le_div_iff₀ (by positivity)]
  have he := Nat.lt_floor_add_one (2*(u:ℝ)*m^(δ/2)*(h+1))
  have hs : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  unfold allowanceCells
  linarith [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (u:ℝ)*m^(δ/2)*h)]

theorem adaptive_uniform (hu : 0 < u) (hω : 0 < ω) (hδ : 0 < δ) (hδ' : δ < ω/2)
    (hξ : 0 < ξ) (ht : (ξ+τ)*u ≤ δ/2) (hε : 0 < ε) :
    ∀ᶠ m : ℝ in atTop, ∀ (V B : Type) [Fintype V] [DecidableEq V]
      [Fintype B] [DecidableEq B] [Nonempty B],
      Fintype.card B ≤ m^(ω/2) → Fintype.card B ≤ m^τ →
      ∀ (P Q : Law (V → B)) (T D : Finset V), Mask (m^(-ξ)) P T →
      ∀ h : ℝ, 0 ≤ h → (∀ y, Q.wt y ≤ (2:ℝ)^h * P.wt y) →
        Partitioned u ⌈m^δ⌉₊ (allowanceCells u m δ h) (weakRate m δ) (m^(-ω)) ε Q T D := by
  filter_upwards [eventually_gt_atTop (1:ℝ),thin_general hu hω hδ hδ' hξ ht hε] with m hm hcost
  have hp : 0 < m := by linarith
  intro V B _ _ _ _ _ hb hb' P Q T D hP h hh hQ
  have hc := hcost B hb hb' _ _ (by positivity) (allowanceCells_budget hu hm hδ hh)
  obtain ⟨f,hf,hs,hd⟩ := hc.cost
  exact adaptivepartition hP (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos hm.le (by linarith)) (by positivity) hQ D
    hc.qpos hc.qle hε.le hf hc.apos hc.kpos hs hd

end Frag
