import DepthPosterior

/-! Fresh thinning of the first mask. A simultaneous exceptional-set
estimate holds for any choice of good events at the next stage. -/
noncomputable section
namespace Comparison.Depth
open Finset Frag
open scoped Classical
variable {V Y : Type} [Fintype V] [DecidableEq V] [Fintype Y]
    {p v t b d ε : ℝ} {P : Law Y} {s : Sample (Pair V Y)}

abbrev Node (V Y : Type) := Hall (Finset V) V Y

def thin (s : Sample (Pair V Y)) (ht : 0 < t) (ht' : t ≤ 1) : Sample (Node V Y) :=
  s.bind fun a => (Sample.mask t ht.le ht').bind fun E =>
    Sample.pure (a.1.2,a.1.1 ∩ E,a.2)

lemma thin_eq (s : Sample (Pair V Y)) (ht : 0 < t) (ht' : t ≤ 1)
    (f : Node V Y → ℝ) :
    thin s ht ht' f = s (fun a => draw t (fun E => f (a.1.2,a.1.1 ∩ E,a.2))) := rfl

lemma thin_mass (s : Sample (Pair V Y)) (ht : 0 < t) (ht' : t ≤ 1) :
    (thin s ht ht').mass = s.mass := by simp [Sample.mass,thin_eq,draw_const]

lemma Output.thinned (ho : Output P v p b d s)
    (ht : 0 < t) (ht' : t ≤ 1) (hv : 0 < v) (hp : 0 < p) (hp' : p ≤ 1)
    (Q : Node V Y → Prop) :
    Input P (Sample.mask p hp.le hp') (v*t) b d ((thin s ht ht').keep Q) := by
  constructor
  · exact ((Sample.keep_le _ Q (f:=fun _ => 1) (fun _ => zero_le_one)).trans_eq
      (thin_mass _ _ _)).trans ho.upper
  · intro f hf
    refine (Sample.keep_le _ _ (fun _ => hf _ _)).trans ?_
    rw [thin_eq]
    have h := ho.base (fun y A => draw t (fun E => f y (A ∩ E)))
      (fun _ _ => draw_nn ht.le ht' (fun _ => hf _ _))
    simpa only [draw_meet hv ht] using h
  · intro f hf
    refine (Sample.keep_le _ _ (fun _ => hf _ _)).trans ?_
    rw [thin_eq]
    have h := ho.joint (fun _ a => draw t (fun E => f a.2 (a.1 ∩ E)))
      (fun _ _ => draw_nn ht.le ht' (fun _ => hf _ _))
    refine h.trans_eq ?_
    rw [Sample.const,Sample.law_mass,one_mul,draw_swap]
    change d * draw p (fun W => draw v (fun A => draw t (fun E => f W (A ∩ E)))) =
      d * draw p (fun W => draw (v*t) (f W))
    simp only [draw_meet hv ht]

omit [DecidableEq V] in
lemma after_integrate (s : Sample (Pair V Y)) {a : Masks V} (hm : 0 < marginal s a)
    (f : Y → ℝ) :
    ∑ y, s.wt (a,y) * f y = marginal s a * Sample.law (after s a hm) f := by
  change _ = _ * (∑ y, s.wt (a,y) / marginal s a * f y)
  rw [mul_sum]
  exact sum_congr rfl fun y _ => by field_simp

lemma Output.keep_thin (ho : Output P v p b d s)
    (ht : 0 < t) (ht' : t ≤ 1) (hv : 0 < v) (hv' : v ≤ 1)
    (hp : 0 < p) (hp' : p ≤ 1) (he : 0 < ε)
    (Q : Node V Y → Prop)
    (hq : ∀ a, covered s v p ε a → ∀ hm : 0 < marginal s a,
      Sample.law (after s a hm) (fun y => draw t
        (fun E => ind Q (a.2,a.1 ∩ E,y))) ≥ 1-ε) :
    s.mass - 2*ε ≤ ((thin s ht ht').keep Q).mass := by
  have hh : s.mass ≤ (thin s ht ht').prob Q +
      (ε*s.mass + s.prob (fun a => ¬ covered s v p ε a.1)) := by
    unfold Sample.prob
    rw [thin_eq,s.sum,s.sum,← marginal_sum,mul_sum]
    simp only [Fintype.sum_prod_type,← sum_add_distrib]
    refine sum_le_sum fun A _ => sum_le_sum fun W _ => ?_
    dsimp only
    by_cases ha : covered s v p ε (A,W)
    · have hm := ha.pos hv.le hv' hp.le hp' he.le
      simp only [ind,ha,not_true_eq_false,if_false,mul_zero,sum_const_zero,add_zero]
      have h := mul_le_mul_of_nonneg_left (hq _ ha hm) hm.le
      rw [← after_integrate] at h
      rw [mul_sub,mul_one] at h
      rw [mul_comm ε]
      exact sub_le_iff_le_add.mp h
    · simp only [show ∀ y : Y, ind (fun a : Pair V Y => ¬ covered s v p ε a.1) ((A,W),y) = 1 by intro y; simp [ind,ha],mul_one]
      refine le_trans (le_add_of_nonneg_left (mul_nonneg he.le (marginal_nn s (A,W)))) ?_
      exact le_add_of_nonneg_left (sum_nonneg fun _ _ =>
        mul_nonneg (s.nn _) (draw_nn ht.le ht' (fun _ => ind_nn _ _)))
  have heu := Output.uncovered s hv.le hv' hp.le hp' he.le
  have hq' : ((thin s ht ht').keep Q).mass = (thin s ht ht').prob Q := by
    rw [Sample.keep_mass,Sample.prob_eq,Sample.prob_eq,mass_neg,Sample.total,sub_sub_cancel]
  rw [hq']
  linarith only [heu,hh,mul_le_of_le_one_right he.le ho.upper]

end Comparison.Depth
