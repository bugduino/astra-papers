import SparseUpper

/-! A moving avoidance rate in the sparse-source iteration. Choose
d = 1 - 1/y for a small power y of the size scale. An exponential
moment with parameter 2y and about y² observations suffices. -/
noncomputable section
namespace Frag.Slow
open Sparse Filter
open Real (log exp)
variable {y N R S ρ β γ D : ℝ} {u : ℕ}

def d (y : ℝ) := 1 - 1/y
def σ (y : ℝ) := 1/(32*y^2)
def a (y : ℝ) := 1/(4*y)
def L (y : ℝ) := 2*y
def reps (y : ℝ) := ⌈y^2⌉₊

lemma decay (hy : 1 ≤ y) : exp (a y) * (d y + exp (-L y)) ≤ exp (-a y) := by
  have hp : 0 < y := by linarith
  have he : exp (-L y) ≤ 1/(2*y) := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by positivity)
      (by unfold L; linarith [Real.add_one_le_exp (2*y)])
  have he' : d y + exp (-L y) ≤ exp (-a y + -a y) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    refine (add_le_add (le_refl (d y)) he).trans (le_of_eq ?_)
    unfold d a
    field_simp
    ring
  refine (mul_le_mul_of_nonneg_left he' (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [← Real.exp_add]
  congr 1; ring

lemma tune (hy : 1 ≤ y) : Tune (d y) (σ y) (a y) (L y) := by
  have hp : 0 < y := by linarith
  have ha : 0 < a y := by unfold a; positivity
  refine ⟨sub_nonneg.mpr ((div_le_one hp).mpr hy),ha,by unfold L; positivity,?_,
    by unfold σ; positivity,?_,(decay hy).trans_lt (Real.exp_lt_one_iff.mpr (by linarith))⟩
  · unfold σ L a
    apply le_of_eq
    field_simp
    ring
  · unfold σ
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)

lemma observations (hy : 1 ≤ y) (hr : 4*y^2 < R)
    (hn : 0 < N) (he : 4*(D+u+1)*log N ≤ y) :
    0 < reps y ∧ 2*(reps y:ℝ) < R ∧
      exp (-(reps y:ℝ)) ≤ N^(-(D+u+1)) ∧
      (exp (a y) * (d y+exp (-L y)))^(reps y) ≤ N^(-(D+u+1)) := by
  have hp : 0 < y := by linarith
  have hy' : y^2 ≤ (reps y:ℝ) := Nat.le_ceil _
  have hx : (reps y:ℝ) < y^2+1 := Nat.ceil_lt_add_one (sq_nonneg _)
  have ht := tune hy
  have hd := ht.hd
  have hσ : -(a y) * (reps y:ℝ) ≤ -(D+u+1)*log N := by
    rw [neg_mul,neg_mul,neg_le_neg_iff]
    unfold a
    rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right he hp.le]
  refine ⟨Nat.ceil_pos.mpr (by positivity),by nlinarith,?_,?_⟩
  · rw [← Real.log_le_log_iff (Real.exp_pos _) (Real.rpow_pos_of_pos hn _),Real.log_exp,
       Real.log_rpow hn]
    nlinarith
  · refine (pow_le_pow_left₀ (by positivity) (decay hy) _).trans ?_
    rw [← Real.exp_nat_mul,← Real.log_le_log_iff (Real.exp_pos _) (Real.rpow_pos_of_pos hn _),
      Real.log_exp,Real.log_rpow hn,mul_comm]
    exact hσ

lemma scales (hu : 0 < u) (hγ : 0 < γ) (hg : γ * slack u ≤ 1)
    (hg' : γ * slack u ≤ β) :
    ∀ᶠ N : ℝ in atTop, ∀ {y l}, 1 ≤ y → 2*l ≤ 32/(σ y)*N^(-β) → 0 < l →
      1024*(3*u+1:ℝ)*y^4 ≤ N^γ → Scale u N (N^γ) (N^(-β)) l (σ y) := by
  filter_upwards [level_eventual hγ β u,eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop hγ).eventually (eventually_gt_atTop 4)] with N hlevel hn hr
  intro y l hy hls hl hbound
  have hpos : 0 < N := by linarith
  have ht := tune hy
  refine ⟨hu,hr,?_,Real.rpow_pos_of_pos hpos _,?_,hl,?_,ht.hσ,ht.hσ',hlevel,?_⟩
  · rw [← Real.rpow_mul_natCast hpos.le]
    have he : γ*(deg u:ℝ) ≤ 1 := (mul_le_mul_of_nonneg_left
      (show (deg u:ℝ) ≤ slack u by exact_mod_cast deg_le_slack hu) hγ.le).trans hg
    simpa using Real.rpow_le_rpow_of_exponent_le hn.le he
  · rw [← Real.rpow_mul_natCast hpos.le,← Real.rpow_add hpos]
    exact Real.rpow_le_one_of_one_le_of_nonpos hn.le (by linarith)
  · refine hls.trans (mul_le_mul_of_nonneg_right (le_trans ?_ hbound) (by positivity))
    rw [σ,div_div_eq_mul_div,div_one]
    have hh := pow_le_pow_right₀ hy (show 2 ≤ 4 by decide)
    linarith [show 0 ≤ (u:ℝ)*y^4 by positivity]
  · have hp : 0 < y := by linarith
    unfold σ
    field_simp
    rw [le_div_iff₀ (by positivity)]
    linarith

end Frag.Slow
