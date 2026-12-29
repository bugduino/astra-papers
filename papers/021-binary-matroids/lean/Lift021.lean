import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From a monotone linear separator to a strict factorization

All variables are real and unrestricted. The affine projection and all constraints
are specified in coordinates with the option of free equalities.
We first prove the needed finite Farkas alternative by eliminating variables.
-/

namespace Lift021
noncomputable section
open Finset
open scoped Classical

variable {J Z : Type}

private def delta (j : J) : J → ℝ := fun k => if j = k then 1 else 0

private lemma delta_sum [Fintype J] (j : J) (v : J → ℝ) :
    ∑ k, delta j k * v k = v j := by
  simp [delta, ite_mul]

/-- Rows of a one-variable elimination. A zero coefficient retains the old row.
A negative and positive coefficient pair gives the difference between bounds.
Unused indices just produce the zero inequality. -/
private def combine (a : J → ℝ) : J ⊕ J × J → J → ℝ
  | .inl j => if a j = 0 then delta j else fun _ => 0
  | .inr (j,k) => if a j < 0 ∧ 0 < a k
      then fun l => a k * delta j l + (-a j) * delta k l else fun _ => 0

private lemma comb_nonneg (a : J → ℝ) (p : J ⊕ J × J) (l : J) :
    0 ≤ combine a p l := by
  have hd (j : J) : 0 ≤ delta j l := by unfold delta; split <;> simp
  rcases p with j | ⟨j,k⟩
  · simp only [combine]
    split <;> simp [hd]
  · simp only [combine]
    split
    · next h =>
        exact add_nonneg (mul_nonneg h.2.le (hd _))
          (mul_nonneg (neg_nonneg.mpr h.1.le) (hd _))
    · exact le_rfl

private lemma pair_sum [Fintype J] (a v : J → ℝ) (j k : J)
    (hj : a j < 0) (hk : 0 < a k) :
    ∑ l, combine a (.inr (j,k)) l * v l = a k * v j + (-a j) * v k := by
  simp only [combine, if_pos (And.intro hj hk), add_mul, mul_assoc,
    sum_add_distrib, ← mul_sum, delta_sum]

private lemma comb_zero [Fintype J] (a : J → ℝ) (p : J ⊕ J × J) :
    ∑ l, combine a p l * a l = 0 := by
  rcases p with j | ⟨j,k⟩
  · by_cases h : a j = 0
    · simp [combine, h, delta_sum]
    · simp [combine, h]
  · by_cases h : a j < 0 ∧ 0 < a k
    · rw [pair_sum a a j k h.1 h.2]
      ring
    · simp [combine, h]

private lemma eliminate [Fintype J] (a b : J → ℝ)
    (h : ∀ p, 0 ≤ ∑ j, combine a p j * b j) :
    ∃ t : ℝ, ∀ j, a j * t ≤ b j := by
  have hzero (j : J) (hj : a j = 0) (t : ℝ) : a j * t ≤ b j := by
    simpa [combine, hj, delta_sum] using h (.inl j)
  let negs := univ.filter (fun j => a j < 0)
  let poss := univ.filter (fun j => 0 < a j)
  by_cases hn : negs.Nonempty
  · obtain ⟨u, hu, hmax⟩ := negs.exists_max_image (fun j => b j / a j) hn
    have hu' : a u < 0 := (mem_filter.mp hu).2
    refine ⟨b u / a u, fun j => ?_⟩
    rcases lt_trichotomy (a j) 0 with hj | hj | hj
    · exact (div_le_iff_of_neg' hj).mp (hmax j (mem_filter.mpr ⟨mem_univ _,hj⟩))
    · exact hzero j hj _
    · have hp := h (.inr (u,j))
      rw [pair_sum a b u j hu' hj] at hp
      rw [← mul_div_assoc, div_le_iff_of_neg hu']
      linarith
  · by_cases hp : poss.Nonempty
    · obtain ⟨u, -, hmin⟩ := poss.exists_min_image (fun j => b j / a j) hp
      refine ⟨b u / a u, fun j => ?_⟩
      rcases lt_trichotomy (a j) 0 with hj | hj | hj
      · exact (hn ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩).elim
      · exact hzero j hj _
      · rw [mul_comm]
        exact (le_div_iff₀ hj).mp (hmin j (mem_filter.mpr ⟨mem_univ _,hj⟩))
    · refine ⟨0,fun j => hzero j ?_ _⟩
      rcases lt_trichotomy (a j) 0 with hj | hj | hj
      · exact (hn ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩).elim
      · exact hj
      · exact (hp ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩).elim

private lemma exchange [Fintype J] {I : Type} [Fintype I] (w : I → ℝ)
    (B : I → J → ℝ) (v : J → ℝ) :
    ∑ j, (∑ i, w i * B i j) * v j = ∑ i, w i * ∑ j, B i j * v j := by
  simp only [sum_mul, mul_assoc, mul_sum]
  exact sum_comm

private lemma swap_rows [Fintype J] (s : Finset Z) (A : J → Z → ℝ)
    (b w : J → ℝ) (z : Z → ℝ) :
    ∑ j, w j * (b j - ∑ i ∈ s, A j i * z i) =
      (∑ j, w j * b j) - ∑ i ∈ s, (∑ j, w j * A j i) * z i := by
  simp only [mul_sub, sum_sub_distrib, mul_sum, sum_mul, mul_assoc]
  rw [sum_comm (s := s)]

private theorem feasible (s : Finset Z) :
    ∀ {I : Type} [Fintype I] (A : I → Z → ℝ) (b : I → ℝ),
    (∀ w : I → ℝ, (∀ j, 0 ≤ w j) →
      (∀ i ∈ s, ∑ j, w j * A j i = 0) → 0 ≤ ∑ j, w j * b j) →
    ∃ z : Z → ℝ, ∀ j, ∑ i ∈ s, A j i * z i ≤ b j := by
  induction s using Finset.induction_on with
  | empty =>
    intro I _ A b h
    refine ⟨fun _ => 0, fun j => ?_⟩
    have hd (k : I) : 0 ≤ delta j k := by unfold delta; split <;> simp
    simpa [delta_sum] using h (delta j) hd (by simp)
  | @insert i s hi ih =>
    intro I _ A b h
    let a : I → ℝ := fun j => A j i
    let W := combine a
    let A' := fun p k => ∑ j, W p j * A j k
    let b' := fun p => ∑ j, W p j * b j
    have hc : ∀ w : I ⊕ I × I → ℝ, (∀ p, 0 ≤ w p) →
        (∀ k ∈ s, ∑ p, w p * A' p k = 0) → 0 ≤ ∑ p, w p * b' p := by
      intro w hw he
      change 0 ≤ ∑ p, w p * ∑ j, W p j * b j
      rw [← exchange]
      apply h
      · intro j
        exact sum_nonneg (fun p _ => mul_nonneg (hw p) (comb_nonneg a p j))
      · intro k hk
        rw [exchange w W (fun j => A j k)]
        rcases mem_insert.mp hk with rfl | hk'
        · change ∑ p, w p * ∑ j, combine a p j * a j = 0
          simp [comb_zero]
        · exact he k hk'
    obtain ⟨z, hz⟩ := ih A' b' hc
    have hred (p : I ⊕ I × I) :
        0 ≤ ∑ j, W p j * (b j - ∑ k ∈ s, A j k * z k) := by
      rw [swap_rows]
      exact sub_nonneg.mpr (hz p)
    obtain ⟨t, ht⟩ := eliminate a (fun j => b j - ∑ k ∈ s, A j k * z k) hred
    refine ⟨Function.update z i t, fun j => ?_⟩
    have same : ∑ k ∈ s, A j k * Function.update z i t k = ∑ k ∈ s, A j k * z k := by
      apply sum_congr rfl
      intro k hk
      rw [Function.update_of_ne (show k ≠ i by rintro rfl; contradiction)]
    rw [sum_insert hi, Function.update_self, same]
    exact le_sub_iff_add_le.mp (ht j)

/-- Farkas alternative for finite systems in unrestricted real variables. -/
theorem farkas [Fintype J] [Fintype Z] (A : J → Z → ℝ) (b : J → ℝ)
    (h : ¬ ∃ z : Z → ℝ, ∀ j, ∑ i, A j i * z i ≤ b j) :
    ∃ w : J → ℝ, (∀ j, 0 ≤ w j) ∧ (∀ i, ∑ j, w j * A j i = 0) ∧
      (∑ j, w j * b j) < 0 := by
  by_contra! h'
  apply h
  apply feasible
  exact fun w hw he => h' w hw (fun i => he i (mem_univ i))

private theorem normalized [Fintype J] [Fintype Z] (A : J → Z → ℝ) (b : J → ℝ)
    (h : ¬ ∃ z : Z → ℝ, ∀ j, ∑ i, A j i * z i ≤ b j) :
    ∃ (ε : ℝ) (w : J → ℝ), 0 < ε ∧ (∀ j, w j ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ z : Z → ℝ, ε + ∑ j, (b j - ∑ i, A j i * z i) * w j = 0 := by
  obtain ⟨w, hw, hzero, hneg⟩ := farkas A b h
  let D := 1 + ∑ j, w j
  have hp : 0 < D := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg (fun j _ => hw j))
  refine ⟨-(D⁻¹ * ∑ j, w j * b j), fun j => D⁻¹ * w j, ?_, ?_, ?_⟩
  · exact neg_pos.mpr (mul_neg_of_pos_of_neg (inv_pos.mpr hp) hneg)
  · intro j
    refine ⟨mul_nonneg (inv_nonneg.mpr hp.le) (hw j), ?_⟩
    change D⁻¹ * w j ≤ 1
    rw [← div_eq_inv_mul, div_le_iff₀ hp, one_mul]
    exact (single_le_sum (f := w) (fun k _ => hw k) (mem_univ j)).trans
      (le_add_of_nonneg_left zero_le_one)
  · intro z
    have H := swap_rows univ A b w z
    simp only [hzero, zero_mul, sum_const_zero, sub_zero] at H
    rw [neg_add_eq_zero]
    conv_lhs => rw [← H, mul_sum]
    apply sum_congr rfl
    intro j _
    ring

variable {X Y E : Type} [Fintype E] [Fintype J] [Fintype Z]

/-- Apply the alternative to the original inequalities and the dominance test
together. The certificate is valid at every possible choice of auxiliary variables. -/
private theorem rejection (A : J → Z → ℝ) (b : J → ℝ) (P : E → Z → ℝ)
    (c v : E → ℝ)
    (h : ¬ ∃ z : Z → ℝ, (∀ j, ∑ i, A j i * z i ≤ b j) ∧
      (∀ e, c e + ∑ i, P e i * z i ≤ v e)) :
    ∃ (ε : ℝ) (w : J ⊕ E → ℝ), 0 < ε ∧ (∀ j, w j ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ z : Z → ℝ, ε + ((∑ j, (b j - ∑ i, A j i * z i) * w (.inl j)) +
        ∑ e, (v e - (c e + ∑ i, P e i * z i)) * w (.inr e)) = 0 := by
  let B := Sum.elim A P
  let r := Sum.elim b (fun e => v e - c e)
  have impossible : ¬ ∃ z : Z → ℝ, ∀ k, ∑ i, B k i * z i ≤ r k := by
    rintro ⟨z, hz⟩
    exact h ⟨z, fun j => hz (.inl j), fun e => (le_sub_iff_add_le'.mp (hz (.inr e)))⟩
  obtain ⟨ε, w, he, hw, H⟩ := normalized B r impossible
  refine ⟨ε, w, he, hw, fun z => ?_⟩
  simpa only [Fintype.sum_sum_type, B, r, Sum.elim_inl, Sum.elim_inr, sub_add_eq_sub_sub]
    using H z

/-- The nonnegative residual uses two coordinate terms. -/
private lemma residual (u v p w : ℝ) :
    u * (1 - v) + (v - p) * w =
      (u - p) * w + (u * ((1 - w) * (1 - v)) + (1 - u) * (w * v)) := by
  ring

/-- The nonnegative part has the original rows and three rows per input. -/
theorem factor_count :
    Fintype.card (J ⊕ E ⊕ E ⊕ E) = Fintype.card J + 3 * Fintype.card E := by
  simp only [Fintype.card_sum]
  ring

/-- Keep the row slack identity for discarding constraints that are always tight. -/
private theorem factor_lift (A : J → Z → ℝ) (b : J → ℝ) (P : E → Z → ℝ) (c : E → ℝ)
    (U : X → E → ℝ) (V : Y → E → ℝ)
    (hU : ∀ x e, U x e ∈ Set.Icc (0:ℝ) 1) (hV : ∀ y e, V y e ∈ Set.Icc (0:ℝ) 1)
    (z : X → Z → ℝ)
    (hz : ∀ x, (∀ j, ∑ i, A j i * z x i ≤ b j) ∧
        (∀ e, c e + ∑ i, P e i * z x i ≤ U x e))
    (no : ∀ y, ¬ ∃ z : Z → ℝ, (∀ j, ∑ i, A j i * z i ≤ b j) ∧
        (∀ e, c e + ∑ i, P e i * z i ≤ V y e)) :
    ∃ (ε : Y → ℝ) (a : (J ⊕ E ⊕ E ⊕ E) → X → ℝ) (d : (J ⊕ E ⊕ E ⊕ E) → Y → ℝ),
      (∀ y, 0 < ε y) ∧ (∀ j x, 0 ≤ a j x) ∧ (∀ j y, 0 ≤ d j y) ∧
      (∀ j x, a (.inl j) x = b j - ∑ i, A j i * z x i) ∧
      ∀ x y, ∑ e, U x e * (1 - V y e) = ε y + ∑ j, a j x * d j y := by
  choose ε w he hw H using fun y => rejection A b P c (V y) (no y)
  let p := fun x e => c e + ∑ i, P e i * z x i
  let lam := fun y e => w y (Sum.inr e)
  let a : (J ⊕ E ⊕ E ⊕ E) → X → ℝ :=
    Sum.elim (fun j x => b j - ∑ i, A j i * z x i)
      (Sum.elim (fun e x => U x e - p x e)
        (Sum.elim (fun e x => U x e) (fun e x => 1 - U x e)))
  let d : (J ⊕ E ⊕ E ⊕ E) → Y → ℝ :=
    Sum.elim (fun j y => w y (.inl j))
      (Sum.elim (fun e y => lam y e)
        (Sum.elim (fun e y => (1 - lam y e) * (1 - V y e)) (fun e y => lam y e * V y e)))
  refine ⟨ε, a, d, he, ?_, ?_, fun _ _ => rfl, ?_⟩
  · rintro (j | e | e | e) x
    · exact sub_nonneg.mpr ((hz x).1 j)
    · exact sub_nonneg.mpr ((hz x).2 e)
    · exact (hU x e).1
    · exact sub_nonneg.mpr (hU x e).2
  · rintro (j | e | e | e) y
    · exact (hw y (.inl j)).1
    · exact (hw y (.inr e)).1
    · exact mul_nonneg (sub_nonneg.mpr (hw y (.inr e)).2) (sub_nonneg.mpr (hV y e).2)
    · exact mul_nonneg (hw y (.inr e)).1 (hV y e).1
  · intro x y
    have hh := H y (z x)
    have rr := congrArg (fun f : E → ℝ => ∑ e, f e)
      (funext fun e => residual (U x e) (V y e) (p x e) (lam y e))
    simp only [sum_add_distrib, p, lam] at rr
    simp only [Fintype.sum_sum_type, a, d, Sum.elim_inl, Sum.elim_inr, p, lam]
    linarith only [hh,rr]

/-- Acceptance and rejection by the upward closure of an affine image of a
polyhedron imply a factorization of the directed disagreement table. Both
families may be arbitrary points of the unit cube. The first term is positive
on the entire table, including when no quantitative gap is assumed. -/
theorem factor (A : J → Z → ℝ) (b : J → ℝ) (P : E → Z → ℝ) (c : E → ℝ)
    (U : X → E → ℝ) (V : Y → E → ℝ)
    (hU : ∀ x e, U x e ∈ Set.Icc (0:ℝ) 1) (hV : ∀ y e, V y e ∈ Set.Icc (0:ℝ) 1)
    (yes : ∀ x, ∃ z : Z → ℝ, (∀ j, ∑ i, A j i * z i ≤ b j) ∧
        (∀ e, c e + ∑ i, P e i * z i ≤ U x e))
    (no : ∀ y, ¬ ∃ z : Z → ℝ, (∀ j, ∑ i, A j i * z i ≤ b j) ∧
        (∀ e, c e + ∑ i, P e i * z i ≤ V y e)) :
    ∃ (ε : Y → ℝ) (a : (J ⊕ E ⊕ E ⊕ E) → X → ℝ) (d : (J ⊕ E ⊕ E ⊕ E) → Y → ℝ),
      (∀ y, 0 < ε y) ∧ (∀ j x, 0 ≤ a j x) ∧ (∀ j y, 0 ≤ d j y) ∧
      ∀ x y, ∑ e, U x e * (1 - V y e) = ε y + ∑ j, a j x * d j y := by
  choose z hz using yes
  obtain ⟨ε, a, d, he, ha, hd, -, h⟩ := factor_lift A b P c U V hU hV z hz no
  exact ⟨ε, a, d, he, ha, hd, h⟩

/-- Each equality gives two opposite inequalities with zero slack. Neither
contributes a term to the factorization. -/
theorem factor_free {K : Type} [Fintype K]
    (A : J → Z → ℝ) (b : J → ℝ) (B : K → Z → ℝ) (r : K → ℝ)
    (P : E → Z → ℝ) (c : E → ℝ)
    (U : X → E → ℝ) (V : Y → E → ℝ)
    (hU : ∀ x e, U x e ∈ Set.Icc (0:ℝ) 1) (hV : ∀ y e, V y e ∈ Set.Icc (0:ℝ) 1)
    (yes : ∀ x, ∃ z : Z → ℝ, (∀ j, ∑ i, A j i * z i ≤ b j) ∧
        (∀ k, ∑ i, B k i * z i = r k) ∧ (∀ e, c e + ∑ i, P e i * z i ≤ U x e))
    (no : ∀ y, ¬ ∃ z : Z → ℝ, (∀ j, ∑ i, A j i * z i ≤ b j) ∧
        (∀ k, ∑ i, B k i * z i = r k) ∧ (∀ e, c e + ∑ i, P e i * z i ≤ V y e)) :
    ∃ (ε : Y → ℝ) (a : (J ⊕ E ⊕ E ⊕ E) → X → ℝ) (d : (J ⊕ E ⊕ E ⊕ E) → Y → ℝ),
      (∀ y, 0 < ε y) ∧ (∀ j x, 0 ≤ a j x) ∧ (∀ j y, 0 ≤ d j y) ∧
      ∀ x y, ∑ e, U x e * (1 - V y e) = ε y + ∑ j, a j x * d j y := by
  let A' := Sum.elim A (Sum.elim B (fun k i => -B k i))
  let b' := Sum.elim b (Sum.elim r (fun k => -r k))
  choose z h using yes
  have tight (p : K ⊕ K) (x : X) :
      ∑ i, A' (.inr p) i * z x i = b' (.inr p) := by
    rcases p with k | k
    · exact (h x).2.1 k
    · simpa only [A', b', Sum.elim_inr, neg_mul, sum_neg_distrib] using
        congrArg Neg.neg ((h x).2.1 k)
  have hz (x : X) : (∀ j, ∑ i, A' j i * z x i ≤ b' j) ∧
      (∀ e, c e + ∑ i, P e i * z x i ≤ U x e) := by
    refine ⟨?_, (h x).2.2⟩
    rintro (j | p)
    · exact (h x).1 j
    · exact (tight p x).le
  have hno (y : Y) : ¬ ∃ u : Z → ℝ, (∀ j, ∑ i, A' j i * u i ≤ b' j) ∧
      (∀ e, c e + ∑ i, P e i * u i ≤ V y e) := by
    rintro ⟨u, hu, hv⟩
    apply no y
    refine ⟨u, fun j => hu (.inl j), fun k => le_antisymm (hu (.inr (.inl k))) ?_, hv⟩
    simpa only [A', b', Sum.elim_inr, neg_mul, sum_neg_distrib, neg_le_neg_iff]
      using hu (.inr (.inr k))
  obtain ⟨ε, a, d, he, ha, hd, hs, H⟩ := factor_lift A' b' P c U V hU hV z hz hno
  let keep : (J ⊕ E ⊕ E ⊕ E) → ((J ⊕ K ⊕ K) ⊕ E ⊕ E ⊕ E) :=
    Sum.elim (fun j => .inl (.inl j)) Sum.inr
  refine ⟨ε, fun i => a (keep i), fun i => d (keep i), he, fun i => ha (keep i),
    fun i => hd (keep i), fun x y => ?_⟩
  have drop (p : K ⊕ K) : a (.inl (.inr p)) x = 0 := by
    rw [hs, tight, sub_self]
  rw [H]
  simp only [Fintype.sum_sum_type, keep, Sum.elim_inl, Sum.elim_inr, drop, zero_mul,
    sum_const_zero, add_zero]

end
end Lift021
