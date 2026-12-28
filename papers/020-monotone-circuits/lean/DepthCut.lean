import DepthSample

/-! Marginals and exceptions in a single mask transition. -/
noncomputable section
namespace Comparison.Depth
open Finset Frag
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {p t v r : ℝ}

omit [DecidableEq V] in
lemma draw_le (hp : 0 ≤ p) (h1 : p ≤ 1) {f g : Finset V → ℝ}
    (h : ∀ W, f W ≤ g W) : draw p f ≤ draw p g :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h _) (ber_nn hp h1 _)

omit [DecidableEq V] in
lemma draw_nn (hp : 0 ≤ p) (h1 : p ≤ 1) {f : Finset V → ℝ}
    (h : ∀ W, 0 ≤ f W) : 0 ≤ draw p f :=
  sum_nonneg fun _ _ => mul_nonneg (ber_nn hp h1 _) (h _)

omit [DecidableEq V] in
lemma draw_mul (p c : ℝ) (f : Finset V → ℝ) : draw p (fun W => c*f W) = c*draw p f := by
  rw [draw,draw,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

omit [DecidableEq V] in
lemma draw_ind (p : ℝ) (P : Finset V → Prop) :
    draw p (ind P) = mass (ber p) P := (mass_ind _ _).symm

omit [DecidableEq V] in
lemma draw_bad (p : ℝ) (P : Finset V → Prop) :
    draw p (ind fun W => ¬ P W) = fail p P := by rw [draw_ind,fail_mass]

abbrev Masks (V : Type) := Finset V × Finset V

namespace Cut

variable (h : Cut r v t p)
include h in
lemma v1 : v ≤ 1 := h.vle.trans h.rle
include h in
lemma p1 : p ≤ 1 := h.plt.le.trans h.tle
include h in
lemma E0 : 0 < v/r := div_pos h.vpos h.rpos
include h in
lemma E1 : v/r ≤ 1 := (div_le_one h.rpos).mpr h.vle
include h in
lemma W0 : 0 < p/t := div_pos h.ppos h.tpos
include h in
lemma W1 : p/t < 1 := (div_lt_one h.tpos).mpr h.plt

def test (r v t p : ℝ) := v/r * (1-p/t) + p/t

def inflate (t p : ℝ) (l : ℕ) := ((1-p/t)⁻¹)^l

def act (U S : Finset V) : Sample (Masks V) :=
  (Sample.mask (v/r) h.E0.le h.E1).bind fun E =>
    let A := E ∩ U
    (Sample.mask t h.tpos.le h.tle).bind fun T =>
      let Z := (U \ A) ∪ (T ∩ A)
      (Sample.mask (p/t) h.W0.le h.W1.le).bind fun W =>
        Sample.pure (A,Z ∩ (W \ S))

lemma act_eq (U S : Finset V) (f : Masks V → ℝ) :
    h.act U S f = split r v t p U S (fun A W => f (A,W)) := rfl

lemma act_mass (U S : Finset V) : (h.act U S).mass = 1 := by
  simp [Sample.mass,act_eq,split,draw_const]

include h in
lemma inflate_nn (l : ℕ) : 0 ≤ inflate t p l :=
  pow_nonneg (inv_nonneg.mpr (sub_nonneg.mpr h.W1.le)) _

lemma act_density {U S : Finset V} {l : ℕ} (hl : S.card ≤ l) (f : Masks V → ℝ)
    (hf : ∀ u, 0 ≤ f u) :
    h.act U S f ≤ inflate t p l * h.act U ∅ f := by
  refine (h.split_density U S (fun A W => f (A,W)) (fun _ _ => hf _)).trans ?_
  apply mul_le_mul_of_nonneg_right _ ((h.act U ∅).nonneg hf)
  exact pow_le_pow_right₀ ((one_le_inv₀ (sub_pos.mpr h.W1)).mpr
    (sub_le_self _ h.W0.le)) hl

lemma act_ref (f : Masks V → ℝ) :
    draw r (fun U => h.act U ∅ f) = draw v (fun A => draw p (fun W => f (A,W))) :=
  h.split_ref (fun A W => f (A,W))

lemma act_test {U S : Finset V} {P : Masks V → Prop} {Q : Finset V → Prop}
    (hg : ∀ E A W, A ∪ W ⊆ U ∩ E → Disjoint W S → Q E → P (A,W)) :
    (h.act U S).prob (fun a => ¬ P a) ≤ fail (test r v t p) Q := by
  rw [← draw_bad,test,← draw_join h.E0,Sample.prob,act_eq]
  unfold split
  apply draw_le h.E0.le h.E1
  intro E
  dsimp only
  rw [← draw_const (V := V) t (draw (p/t) _)]
  apply draw_le h.tpos.le h.tle
  intro T
  apply draw_le h.W0.le h.W1.le
  intro W
  dsimp only
  unfold ind
  by_cases hh : Q (E ∪ W)
  · have hh' := hg (E ∪ W) (E ∩ U) (((U \ (E ∩ U)) ∪ (T ∩ (E ∩ U))) ∩ (W \ S))
      (by intro i hi; simp only [mem_union,mem_inter,mem_sdiff] at hi ⊢; tauto)
      (disjoint_of_subset_left inter_subset_right sdiff_disjoint) hh
    rw [if_neg (not_not.mpr hh'),if_neg (not_not.mpr hh)]
  · simp [hh]
    split <;> norm_num

end Cut
end Comparison.Depth
