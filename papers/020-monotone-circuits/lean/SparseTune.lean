import SparseScale
/-! Fixed constants in the comparison step, and rounding the degree gap. -/
noncomputable section
namespace Sparse
open Filter
open Real (log exp)
variable {u r : ℕ} {N R S l σ a L d : ℝ}

structure Tune (d σ a L : ℝ) : Prop where
  hd : 0 ≤ d
  ha : 0 < a
  hL : 0 ≤ L
  hs : 4*σ*L ≤ a
  hσ : 0 < σ
  hσ' : σ ≤ 1/8
  decay : exp a * (d+exp (-L)) < 1

theorem tune_exists (hd : 0 ≤ d) (hd' : d < 1) :
    ∃ σ a L, Tune d σ a L := by
  let L := -log ((1-d)/2)
  have he : exp (-L) = (1-d)/2 := by
    unfold L
    rw [neg_neg,Real.exp_log (by linarith)]
  have hL : 0 < L := neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  let a := -(log (d+exp (-L)))/2
  have hn := Real.log_neg (show 0 < d+exp (-L) by linarith) (by linarith)
  have ha : 0 < a := by unfold a; linarith
  let σ := min (1/8) (a/(4*L))
  have hs : 0 < σ := lt_min (by norm_num) (by positivity)
  refine ⟨σ,a,L,hd,ha,hL.le,?_,hs,min_le_left _ _,?_⟩
  · have hh : σ ≤ a/(4*L) := min_le_right _ _
    linarith [(le_div_iff₀ (by positivity : 0 < 4*L)).mp hh]
  · have hpos : 0 < d+exp (-L) := by linarith
    apply (Real.log_lt_log_iff (mul_pos (Real.exp_pos _) hpos) one_pos).mp
    rw [Real.log_mul (Real.exp_pos _).ne' hpos.ne',Real.log_exp,Real.log_one]
    unfold a
    linarith

def gapSize (u : ℕ) (R : ℝ) := ⌈R^(u+1)⌉₊

theorem gap_large (hR : 4 < R) (u : ℕ) : 1 < gapSize u R := by
  have h : (1:ℝ) < R^(u+1) := one_lt_pow₀ (by linarith) (by omega)
  exact_mod_cast h.trans_le (Nat.le_ceil _)

theorem gap_small (hR : 4 < R) (u : ℕ) : (gapSize u R : ℝ) ≤ 2*R^(u+1) := by
  have h : (1:ℝ) ≤ R^(u+1) := one_le_pow₀ (by linarith)
  exact (Nat.ceil_lt_add_one (zero_le_one.trans h)).le.trans (by linarith)

theorem scale_compare (h : Scale u N R S l σ) (ht : Tune d σ a L)
    (hr : 0 < r) (hr' : 2*(r:ℝ) < R) (hu : 8*(u:ℝ)^2*(u+1) ≤ a*R) :
    Compare a L σ R⁻¹ r u (gapSize u R) := by
  have hpos := h.pos
  have ha := ht.ha
  refine ⟨ha,ht.hL,ht.hs,hr,?_,gap_large h.hr _,h.hu,hu.trans ?_⟩
  · rw [← mul_assoc,← div_eq_mul_inv,div_lt_iff₀ hpos]
    linarith
  · calc
      _ = a * (R⁻¹)^u * R^(u+1) := by
        rw [pow_succ,inv_pow]
        field_simp; ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by linarith [inv_pos.mpr hpos]) _) ha.le)
        (Nat.le_ceil _) (by positivity) (by positivity)

theorem scale_factor (h : Scale u N R S l σ) (ht : Tune d σ a L)
    (hc : 4*(u:ℝ)*(u+1)*2^u ≤ a*R) :
    factor u (gapSize u R) R⁻¹ a ≤ R^(slack u) := by
  have hpos := h.pos
  have ha := ht.ha
  unfold factor
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ 4*(u:ℝ)*(u+1)*(2*R^(u+1))^u :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (gap_small h.hr u) _) (by positivity)
    _ = (4*(u:ℝ)*(u+1)*2^u) * R^((u+1)*u) := by rw [pow_mul,mul_pow]; ring
    _ ≤ (a*R) * R^((u+1)*u) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = R^((u+1)*u+u+1) * (a*(R⁻¹)^u) := by
      rw [pow_succ,pow_add,inv_pow]
      field_simp; ring
    _ ≤ _ := mul_le_mul (pow_le_pow_right₀ h.one (factor_slack u))
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith [inv_pos.mpr hpos]) _) ha.le)
      (by positivity) (by positivity)

theorem penalty_bound (V : Type*) [Fintype V] [DecidableEq V]
    (hu : 0 < u) (hn : (Fintype.card V : ℝ) ≤ N)
    (hN : 1+(u+1:ℝ)*2^u ≤ N) (D : ℝ)
    (h1 : exp (-(r:ℝ)) ≤ N^(-(D+u+1)))
    (h2 : (exp a * (d + exp (-L)))^r ≤ N^(-(D+u+1))) :
    Tilt.penaltyCost V r d L a r u ≤ N^(-D) := by
  have hN' : 1 ≤ N := by
    have hh : (0:ℝ) ≤ (u+1:ℝ)*2^u := by positivity
    linarith
  have hpos : 0 < N := by linarith
  have hs : ((smallSets V u).card:ℝ) ≤ (u+1:ℝ)*(2*N)^u := by
    have hh : ((smallSets V u).card : ℝ) ≤
        (u+1:ℝ)*((Fintype.card V:ℝ)+1)^u := by exact_mod_cast smallSets_card V u
    exact hh.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) u) (by positivity))
  have hcard : (Fintype.card V:ℝ) ≤ N^u :=
    hn.trans (le_self_pow₀ hN' hu.ne')
  unfold Tilt.penaltyCost
  calc
    _ ≤ ((Fintype.card V:ℝ) + (smallSets V u).card) * N^(-(D+u+1)) := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
        (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ ≤ (N*N^u) * N^(-(D+u+1)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply (add_le_add hcard hs).trans
      rw [mul_pow]
      linarith [mul_le_mul_of_nonneg_right hN (pow_nonneg hpos.le u)]
    _ = _ := by
      rw [← Real.rpow_natCast,show N * N^(u:ℝ) = N^(1 + (u:ℝ)) by rw [Real.rpow_add hpos,Real.rpow_one],
        ← Real.rpow_add hpos]
      congr 1; ring

end Sparse
