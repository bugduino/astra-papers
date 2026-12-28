import DepthFlow

/-! Marginalization of all previous states. A pair with marginal below
ε times the reference can be discarded at a loss of at most ε. -/
noncomputable section
namespace Comparison.Depth
open Finset Frag
open scoped Classical

variable {V Y : Type} [Fintype V] [DecidableEq V] [Fintype Y]
    {p v t r b d ε : ℝ} {P : Law Y} {s : Sample (Pair V Y)}

def marginal (s : Sample (Pair V Y)) (a : Masks V) := ∑ y, s.wt (a,y)
def covered (s : Sample (Pair V Y)) (v p ε : ℝ) (a : Masks V) :=
  ε * (ber v a.1 * ber p a.2) < marginal s a

def after (s : Sample (Pair V Y)) (a : Masks V) (ha : 0 < marginal s a) : Law Y :=
  ⟨fun y => s.wt (a,y) / marginal s a,fun y => div_nonneg (s.nn _) ha.le,by
    simp only [← sum_div]; exact div_self ha.ne'⟩

omit [DecidableEq V] in
lemma marginal_nn (s : Sample (Pair V Y)) (a : Masks V) :
    0 ≤ marginal s a := sum_nonneg fun _ _ => s.nn _

omit [DecidableEq V] in
lemma marginal_sum (s : Sample (Pair V Y)) :
    ∑ a, marginal s a = s.mass := by rw [s.total]; exact (Fintype.sum_prod_type s.wt).symm

omit [DecidableEq V] in
lemma marginal_mul (s : Sample (Pair V Y)) (f : Masks V → ℝ) :
    ∑ a, marginal s a * f a = s (fun a => f a.1) := by
  rw [s.sum]; conv_rhs => rw [Fintype.sum_prod_type]
  simp [marginal,sum_mul]

omit [DecidableEq V] in
lemma covered.pos {a : Masks V} (ha : covered s v p ε a) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (he : 0 ≤ ε) : 0 < marginal s a :=
  lt_of_le_of_lt (mul_nonneg he (mul_nonneg (ber_nn hv hv' _) (ber_nn hp hp' _))) ha

omit [DecidableEq V] in
lemma Output.atom (ho : Output P v p b d s) (a : Masks V) (y : Y) :
    s.wt (a,y) ≤ d * (ber v a.1 * ber p a.2) * P.wt y := by
  rw [s.wt_at]
  refine (ho.joint (fun z c => ind (· = (a,y)) (c,z)) (fun _ _ => ind_nn _ _)).trans_eq ?_
  rcases a with ⟨A,W⟩
  change d * (∑ z, P.wt z * draw v (fun E => draw p
    (fun F => ind (· = ((A,W),y)) ((E,F),z)))) = _
  simp [draw,ind,ite_and,mul_ite]
  ring

omit [DecidableEq V] in
lemma Output.after_bound (ho : Output P v p b d s) {a : Masks V}
    (ha : covered s v p ε a) (hm : 0 < marginal s a)
    (he : 0 < ε) (hd : 0 ≤ d) (y : Y) :
    (after s a hm).wt y ≤ (d/ε)*P.wt y := by
  change _ / _ ≤ _
  rw [div_le_iff₀ hm]
  refine (ho.atom a y).trans ?_
  have h := mul_le_mul_of_nonneg_left (le_of_lt ha) (mul_nonneg (div_nonneg hd he.le) (P.nn y))
  refine le_trans (le_of_eq ?_) h
  field_simp; ring

lemma Output.uncovered (s : Sample (Pair V Y)) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (he' : 0 ≤ ε) :
    s.prob (fun a => ¬ covered s v p ε a.1) ≤ ε := by
  unfold Sample.prob
  change s (fun a => ind (fun m => ¬ covered s v p ε m) a.1) ≤ ε
  rw [← marginal_mul s (ind fun a => ¬ covered s v p ε a)]
  have he : ∑ a : Masks V, ε * (ber v a.1 * ber p a.2) = ε := by
    rw [Fintype.sum_prod_type]
    simp [← mul_sum,ber_sum]
  refine le_trans (sum_le_sum fun a _ => ?_) he.le
  unfold ind
  by_cases ha : covered s v p ε a
  · rw [if_neg (not_not.mpr ha),mul_zero]
    exact mul_nonneg he' (mul_nonneg (ber_nn hv hv' _) (ber_nn hp hp' _))
  · rw [if_pos ha,mul_one]
    exact le_of_not_gt ha
end Comparison.Depth
