import FragReveal
import FragConvolve
import FragProjection

/-! Splitting a random union by thinning. We erase the forbidden
coordinates before using the second mask. This preserves the first
marginal exactly and gives a uniform bound for the joint density. -/
noncomputable section
namespace Comparison.Depth
open Finset Frag Sparse
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {p t v r : ℝ}

def draw (p : ℝ) (f : Finset V → ℝ) := ∑ W, ber p W * f W

lemma draw_const (p c : ℝ) : draw p (fun _ : Finset V => c) = c := by
  simp [draw,← sum_mul,ber_sum]

lemma draw_univ (p : ℝ) (f : Finset V → ℝ) : ref p univ f = draw p f := by
  simp [ref,draw]

omit [DecidableEq V] in
lemma draw_swap (p t : ℝ) (f : Finset V → Finset V → ℝ) :
    draw p (fun V => draw t (f V)) = draw t (fun W => draw p (fun V => f V W)) := by
  unfold draw
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma draw_meet (hp : 0 < p) (ht : 0 < t) (f : Finset V → ℝ) :
    draw p (fun Z => draw t (fun W => f (Z ∩ W))) = draw (p*t) f := by
  unfold draw
  rw [← meet_ber hp ht,push_sum,Fintype.sum_prod_type]
  simp [mul_sum,mul_assoc]

lemma draw_join (hv : 0 < v) (t : ℝ) (f : Finset V → ℝ) :
    draw v (fun Z => draw t (fun W => f (Z ∪ W))) = draw (v*(1-t)+t) f :=
  union_test hv t f

lemma draw_refresh (ht : 0 < t) (A : Finset V) (f : Finset V → ℝ) :
    draw t (fun Z => draw t (fun T => f ((Z \ A) ∪ (T ∩ A)))) = draw t f := by
  rw [← draw_univ t f,← sdiff_union_of_subset (subset_univ A),
    ref_split ht sdiff_disjoint]
  simp [draw,ref,show ∀ x, x ∩ (univ \ A) = x \ A by intro x; ext; simp]

lemma draw_erase (hp : 0 < p) (hp1 : p < 1) (S : Finset V)
    (f : Finset V → ℝ) (hf : ∀ W, 0 ≤ f W) :
    draw p (fun W => f (W \ S)) ≤ ((1-p)⁻¹)^S.card * draw p f := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i S hi ih =>
    let g (W : Finset V) := f (W.erase i)
    have h : draw p g ≤ (1-p)⁻¹ * draw p f := by
      have hh := ref_insert p hp (univ.erase i) i (by simp) f
      rw [insert_erase (mem_univ i),draw_univ] at hh
      rw [inv_mul_eq_div,le_div_iff₀ (by linarith),hh]
      unfold draw ref
      rw [sum_mul]
      refine sum_le_sum fun W _ => ?_
      rw [show W ∩ univ.erase i = W.erase i by ext; simp; tauto,mul_assoc]
      have hW := ber_nn hp.le hp1.le W
      apply mul_le_mul_of_nonneg_left _ hW
      unfold g Sparse.flip
      rw [mul_comm]
      exact le_add_of_nonneg_right (mul_nonneg hp.le (hf _))
    have he (W : Finset V) : f (W \ insert i S) = g (W \ S) := by
      unfold g
      congr 1
      ext
      simp
      tauto
    simp_rw [he,card_insert_of_not_mem hi,pow_succ,mul_assoc]
    exact (ih g (fun W => hf _)).trans (mul_le_mul_of_nonneg_left h
      (pow_nonneg (inv_nonneg.mpr (by linarith)) _))

lemma joint_vertex (hv : 0 < v) (hr0 : 0 < r) (hr : v*(1-t)+t = r)
    (U : Finset V) :
    (fun A => ber v A * shifted t A U) =
      fun A => ber r U * push (ber (v/r)) (fun E => E ∩ U) A := by
  apply by_contains
  intro T
  have hL : mass (fun A => ber v A * shifted t A U) (fun W => T ⊆ W) =
      conv v (fun A C => if T ⊆ A then ber t C else 0) U := by
    refine sum_congr rfl fun A _ => ?_
    by_cases h : T ⊆ A <;> simp [h,shifted,union_comm]
  rw [hL,conv_shift_left hv,hr]
  have hR : mass (fun A => ber r U * push (ber (v/r)) (fun E => E ∩ U) A)
      (fun W => T ⊆ W) =
      ber r U * mass (ber (v/r)) (fun E => T ⊆ E ∩ U) := by
    rw [← push_event (ber (v/r)) (fun E => E ∩ U) (fun W => T ⊆ W)]
    unfold mass
    rw [mul_sum]
    simp [mul_ite]
  rw [hR]
  have he := plant_eq r T U
  change shifted r T U * r ^ T.card = _ at he
  by_cases h : T ⊆ U
  · rw [if_pos h] at he
    simp only [subset_inter_iff,h,and_true,ber_contains (div_pos hv hr0),← he,div_pow]
    field_simp; ring
  · rw [if_neg h] at he
    have hh := (mul_eq_zero.mp he).resolve_right (by positivity)
    simp [hh,mass,subset_inter_iff,h]


lemma draw_expose (hv : 0 < v) (ht : 0 < t) (hr0 : 0 < r)
    (hr : v*(1-t)+t = r) (f : Finset V → Finset V → ℝ) :
    draw r (fun U => draw (v/r) (fun E => draw t
      (fun T => f (E ∩ U) ((U \ (E ∩ U)) ∪ (T ∩ (E ∩ U)))))) =
      draw v (fun A => draw t (f A)) := by
  let g (U A : Finset V) := draw t (fun T => f A ((U \ A) ∪ (T ∩ A)))
  have he (U : Finset V) :
      ber r U * draw (v/r) (fun E => g U (E ∩ U)) =
        ∑ A, (ber v A * shifted t A U) * g U A := by
    change _ = ∑ A, (fun A => ber v A * shifted t A U) A * g U A
    rw [joint_vertex hv hr0 hr]
    simp_rw [mul_assoc, ← mul_sum,push_sum]
    rfl
  change (∑ U, ber r U * draw (v/r) (fun E => g U (E ∩ U))) = _
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  simp_rw [mul_assoc,← mul_sum _ _ (ber v A)]
  apply congrArg (ber v A * ·)
  rw [← draw_refresh ht A]
  change ∑ U, (push (ber t) (fun Z => Z ∪ A) U) * g U A = _
  rw [push_sum]
  simp [g,draw,union_sdiff_right]

def split (r v t p : ℝ) (U S : Finset V) (f : Finset V → Finset V → ℝ) :=
  draw (v/r) fun E =>
    let A := E ∩ U
    draw t fun T =>
      let Z := (U \ A) ∪ (T ∩ A)
      draw (p/t) fun W => f A (Z ∩ (W \ S))

structure Cut (r v t p : ℝ) : Prop where
  rpos : 0 < r
  rle : r ≤ 1
  vpos : 0 < v
  tpos : 0 < t
  tle : t ≤ 1
  ppos : 0 < p
  plt : p < t
  mix : v*(1-t)+t = r
  vle : v ≤ r

lemma Cut.split_ref (h : Cut r v t p) (f : Finset V → Finset V → ℝ) :
    draw r (fun U => split r v t p U ∅ f) = draw v (fun A => draw p (f A)) := by
  unfold split
  simp only [sdiff_empty]
  rw [draw_expose h.vpos h.tpos h.rpos h.mix (fun A Z =>
    draw (p/t) (fun W => f A (Z ∩ W)))]
  exact sum_congr rfl fun A _ => congrArg (ber v A * ·) (by
    dsimp only; rw [draw_meet h.tpos (div_pos h.ppos h.tpos),mul_div_cancel₀ _ h.tpos.ne'])

lemma Cut.split_left (_h : Cut r v t p) (U S : Finset V) (g : Finset V → ℝ) :
    split r v t p U S (fun A _ => g A) = split r v t p U ∅ (fun A _ => g A) := by
  simp [split,draw_const]

lemma Cut.split_density (h : Cut r v t p) (U S : Finset V)
    (f : Finset V → Finset V → ℝ) (hf : ∀ A W, 0 ≤ f A W) :
    split r v t p U S f ≤ ((1-p/t)⁻¹)^S.card * split r v t p U ∅ f := by
  let b := ((1-p/t)⁻¹)^S.card
  have move (s : ℝ) (f : Finset V → ℝ) :
      b * draw s f = draw s (fun E => b * f E) := by
    rw [draw,draw,mul_sum]
    exact sum_congr rfl fun E _ => by ring
  change _ ≤ b * _
  unfold split
  rw [move]
  refine sum_le_sum fun E _ => mul_le_mul_of_nonneg_left ?_
    (ber_nn (div_pos h.vpos h.rpos).le ((div_le_one h.rpos).mpr h.vle) _)
  dsimp only
  rw [move]
  refine sum_le_sum fun T _ => mul_le_mul_of_nonneg_left ?_ (ber_nn h.tpos.le h.tle _)
  dsimp only
  simp only [sdiff_empty]
  exact draw_erase (div_pos h.ppos h.tpos) ((div_lt_one h.tpos).mpr h.plt) S
    (fun W => f (E ∩ U) (((U \ (E ∩ U)) ∪ (T ∩ (E ∩ U))) ∩ W)) (fun _ => hf _ _)

end Comparison.Depth
