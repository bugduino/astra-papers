import RowExact

/-! The row lemma in the parameters of Section 7.4, with C₁ = 1+22D/a.
No dependence of the exceptional set on the forbidden positions. -/
noncomputable section
namespace Comparison.Lifting
open Depth Frag Real Filter
open scoped Classical
variable {m a D : ℝ} {N t : ℕ}

def dagLength (a m : ℝ) (t : ℕ) :=
  if (t:ℝ) < m^(a/2) then 0 else ⌈16*m^(-a/4)*t⌉₊

def common (k a m D : ℝ) (L : ℕ) :=
  ⌊k/((1-3*a)*logb 2 m)⌋₊ + L + ⌊22*D/a*L⌋₊

theorem dag_rows (hD : 1 ≤ D) (ha : 0 < a) (ha' : a < 1/8) :
    ∀ᶠ m : ℝ in atTop, ∀ {I M : Type} [Fintype I] [DecidableEq I] [Fintype M]
    [DecidableEq M] [Nonempty M], (Fintype.card M : ℝ) = m →
      ∀ N : ℕ, m ≤ N → (N:ℝ) ≤ m^D → Fintype.card (I × M) ≤ N →
      ∀ t : ℕ, ∀ k : ℝ, ∀ (S : (I → M) → Prop) (f : (I → M) → ℝ),
      mass (Law.uniform (I → M)).wt (exceptional pointers
        (Law.uniform (I → M)).wt f S (m^(-a/4)) (m^(2*a)) t
        (common k a m D (dagLength a m t))) ≤ (2:ℝ)^(-k) := by
  filter_upwards [space_uniform hD (by positivity : 0 < a/4) (by norm_num : (0:ℝ) < 1/16)
    le_rfl,eventually_gt_atTop 1] with m h hm I M _ _ _ _ _ hM N hmn hn hn' t k S f
  have hp := zero_lt_one.trans hm
  have hs := h N hmn hn
  have hc : Cap m (Law.uniform (I → M)).wt pointers := by
    rw [← hM]; exact pointer_cap
  have hb : m^(3*a) < m :=
    (rpow_lt_rpow_of_exponent_lt hm (by linarith : 3*a < 1)).trans_eq (rpow_one _)
  have hu := row_old hp (by positivity) hb k
  have hlog : logb 2 (m/m^(3*a)) = (1-3*a)*logb 2 m := by
    rw [logb,logb,log_div hp.ne' (by positivity),log_rpow hp]
    ring
  rw [hlog] at hu
  have hx := hs.hx
  have hq : m^(-a/4) = (m^(a/4))⁻¹ := by rw [neg_div,rpow_neg hp.le]
  have hr : m^a ≥ 32 := hx.trans (rpow_le_rpow_of_exponent_le hm.le (by linarith))
  unfold common dagLength
  split
  · next ht =>
    have hh : m^(2*a) + (t:ℝ) ≤ m^(3*a) := by
      have hh := ht.le.trans (rpow_le_rpow_of_exponent_le hm.le (by linarith : a/2 ≤ 2*a))
      rw [show 3*a = 2*a+a by ring,rpow_add hp]
      linarith [mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ m^(2*a)),
        show 0 < m^(2*a) by positivity]
    simpa using prepare_small hc S f (by positivity : 0 < m^(2*a)) hh hb.le
      (by positivity) hu (m^(-a/4))
  · next ht =>
    let L := ⌈16*m^(-a/4)*t⌉₊
    have hh : 16*m^(-a/4)*t ≤ L := Nat.le_ceil _
    have hl : 64*((rounds N:ℝ)+3) ≤ L := by
      have hh' : 16*m^(a/4) ≤ L := by
        have hg := mul_le_mul_of_nonneg_left (le_of_not_gt ht)
          (by positivity : 0 ≤ 16*m^(-a/4))
        rw [mul_assoc,← rpow_add hp,show -a/4+a/2 = a/4 by ring] at hg
        exact hg.trans hh
      have h1 : (1:ℝ) ≤ rounds N := by exact_mod_cast (show 1 ≤ rounds N from Nat.succ_pos _)
      linarith [hs.hr]
    have hq' : m^(-a/4) ≤ 1/2 := by
      rw [hq,← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hcost : (rounds N:ℝ)*2^24 ≤ m^(-a/4)*m^(3*a) := by
      rw [← rpow_add hp]
      exact le_trans (by linarith [hs.hr,Nat.cast_nonneg (α:=ℝ) (rounds N)] :
        (rounds N:ℝ)*2^24 ≤ m^(a/4)) (rpow_le_rpow_of_exponent_le hm.le (by linarith))
    refine prepare_rows hc S f hs.hn hn' (by positivity)
      (rpow_le_rpow_of_exponent_le hm.le (by linarith : 2*a ≤ 3*a)) hb.le hcost
      (by linarith) (by positivity) hu (row_new hm ha hn hs.hn L (by positivity)
        (by positivity) ?_) le_rfl (row_error hs.hn (by positivity) hq' hh hl)
    rw [← rpow_sub hp,show 3*a-2*a = a by ring]
end Comparison.Lifting
