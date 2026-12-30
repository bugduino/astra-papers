import Mathlib.Tactic.GCongr
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Study022
noncomputable section
open Finset
open scoped Classical

variable {ι : Type*}


variable {α β : Type*} [Fintype α] [Fintype β]

/-- Every changed item in the clipped partition is separately dominated
by a common surviving item. The scale may be an arbitrarily large real. -/
theorem clipped (p v : α → ℝ) (g : α) (c t : ℝ)
    (ht : 0 ≤ t) (h0 : ∀ i, 0 ≤ v i)
    (hc : ∀ i, p i ≤ c * v i)
    (hg : ∀ i, c * v i - p i ≤ t * v g) :
    c * (∑ i, v i) - (Fintype.card α : ℝ) * t * (∑ i, v i) ≤ (∑ i, p i) ∧
    (∑ i, p i) ≤ c * ∑ i, v i := by
  constructor
  · have hs := sum_le_sum (s:=univ) (fun i _ => hg i)
    rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, ← mul_assoc] at hs
    have hv : v g ≤ ∑ i, v i := single_le_sum (f:=v) (fun i _ => h0 i) (mem_univ g)
    linarith [mul_le_mul_of_nonneg_left hv (show 0 ≤ (Fintype.card α : ℝ) * t by positivity)]
  · rw [mul_sum]
    exact sum_le_sum fun i _ => hc i

/-- A convex combination of representatives preserves any threshold
met by its weighted mean, including equality. -/
theorem hit (p x : α → ℝ) (T : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (hm : T ≤ ∑ i, p i*x i) :
    ∃ i, T ≤ x i := by
  by_contra! h
  have he : ∃ i, 0 < p i := by
    by_contra! h'
    have h0 := sum_nonpos (s:=univ) fun i _ => h' i
    linarith
  obtain ⟨i,hi⟩ := he
  have hlt : ∑ k, p k*x k < ∑ k, p k*T := sum_lt_sum
    (fun k _ => mul_le_mul_of_nonneg_left (h k).le (hp k))
    ⟨i,mem_univ _,mul_lt_mul_of_pos_left (h i) hi⟩
  rw [← sum_mul, hs, one_mul] at hlt
  exact (not_le.mpr hlt) hm


/-- Quadratic decrease of log masses along either ray away from the mode. -/
theorem rayLog (f : ℕ → ℝ) (s : ℕ) (u : ℝ)
    (h1 : 0 < s → f 1 ≤ f 0)
    (h2 : ∀ i, i+2 ≤ s → f (i+2) + f i + u ≤ 2*f (i+1)) :
    2 * f s + u * s * ((s:ℝ)-1) ≤ 2 * f 0 := by
  have step (i : ℕ) (hi : i < s) : f (i+1) + u*i ≤ f i := by
    induction i with
    | zero => simpa using h1 hi
    | succ i ih =>
      have h := h2 i hi
      push_cast
      linarith [ih (by omega)]
  induction s with
  | zero => simp
  | succ s ih =>
    have prev := ih (fun _ => h1 (by omega)) (fun i hi => h2 i (by omega))
        (fun i hi => step i (by omega))
    have endstep := step s (by omega)
    push_cast
    linarith

theorem rayBound (w : ℕ → ℝ) (s : ℕ) (u : ℝ)
    (hp : ∀ i ≤ s, 0 < w i)
    (h1 : 0 < s → w 1 ≤ w 0)
    (h2 : ∀ i, i+2 ≤ s → w (i+2) * w i * Real.exp u ≤ w (i+1)^2) :
    w s ≤ w 0 * Real.exp (-(u * s * ((s:ℝ)-1))/2) := by
  have hw := hp 0 (Nat.zero_le s)
  have he := hp s le_rfl
  have h := rayLog (fun i => Real.log (w i)) s u
    (fun hs => Real.log_le_log (hp 1 hs) (h1 hs)) (by
      intro i hi
      have ha := hp (i+2) hi
      have hb := hp i (by omega)
      have h := Real.log_le_log (by positivity) (h2 i hi)
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul ha.ne' hb.ne', Real.log_exp, Real.log_pow] at h
      simpa using h)
  apply (Real.log_le_log_iff he (by positivity)).mp
  rw [Real.log_mul hw.ne' (by positivity), Real.log_exp]
  linarith


def accept (w : α → ℝ) (k : β → α → ℝ) (t : ℝ) (x : α) : ℝ :=
  if ∀ j, k j x ≤ t then w x else 0

def distant (w f : α → ℝ) (m r : ℝ) (x : α) : ℝ :=
  if r ≤ |f x-m| then w x else 0

/-- No large marginal. The cardinality multiplier for the collection
of caps appears here. -/
theorem noneCost (w : α → ℝ) (k : β → α → ℝ) (t u e : ℝ) (m : β → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hu : 0 ≤ u)
    (hm : ∀ j, m j ≤ t - 3*u/8)
    (tail : ∀ j, ∑ x, distant w (k j) (m j) (u/4) x ≤ e * ∑ x, w x) :
    (1-(Fintype.card β:ℝ)*e) * ∑ x, w x ≤ ∑ x, accept w k t x := by
  have loss (x : α) : w x - accept w k t x ≤ ∑ j, distant w (k j) (m j) (u/4) x := by
    have hn (j : β) (_h : j ∈ (univ : Finset β)) :
        0 ≤ distant w (k j) (m j) (u/4) x := by
      unfold distant
      split <;> first | exact hw _ | exact le_rfl
    by_cases h : ∀ j, k j x ≤ t
    · simp only [accept,if_pos h,sub_self]
      exact sum_nonneg hn
    simp only [accept, if_neg h, sub_zero]
    push_neg at h
    obtain ⟨j,hj⟩ := h
    refine le_trans ?_ (single_le_sum hn (mem_univ j))
    have step : u/4 ≤ |k j x-m j| := by linarith [hm j,le_abs_self (k j x-m j)]
    exact le_of_eq (by simp [distant,step])
  have hg := sum_le_sum (s:=univ) (fun i _ => loss i)
  rw [sum_sub_distrib,sum_comm] at hg
  have hc := sum_le_sum (s:=univ) (fun i _ => tail i)
  rw [sum_const,card_univ,nsmul_eq_mul] at hc
  linarith

/-- Already restricted to the selected cap. No cardinality multiplier
and no inverse survival probability appear on this branch. -/
theorem oneCost (w : α → ℝ) (k : β → α → ℝ) (j : β) (t u e m : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hu : 0 ≤ u)
    (surv : ∀ x, t < k j x → w x = 0)
    (sep : ∀ i, i ≠ j → ∀ x, k j x + k i x ≤ 2*t-7*u/4)
    (hm : t-5*u/8 ≤ m)
    (tail : ∑ x, distant w (k j) m (u/4) x ≤ e * ∑ x, w x) :
    (1-e) * ∑ x, w x ≤ ∑ x, accept w k t x := by
  have loss (x : α) : w x - accept w k t x ≤ distant w (k j) m (u/4) x := by
    have hn : 0 ≤ distant w (k j) m (u/4) x := by
      unfold distant
      split <;> first | exact hw _ | exact le_rfl
    by_cases h : ∀ i, k i x ≤ t
    · simpa only [accept,if_pos h,sub_self] using hn
    simp only [accept, if_neg h, sub_zero]
    push_neg at h
    obtain ⟨i,hi⟩ := h
    by_cases eq : i = j
    · subst i
      rw [surv x hi]
      exact hn
    have step : u/4 ≤ |k j x-m| := by
      linarith [sep i eq x, neg_le_abs (k j x-m)]
    simp [distant,step]
  have hg := sum_le_sum (s:=univ) (fun i _ => loss i)
  rw [sum_sub_distrib] at hg
  linarith


/-- Distance from the mean is controlled by one tail mass, without
any knowledge of the law on individual items. -/
theorem meanMode (p f : α → ℝ) (m u n : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hu : 0 ≤ u) (hb : ∀ i, |f i - m| ≤ n)
    (tail : n * ∑ i, distant p f m u i ≤ u) :
    |(∑ i, p i*f i) - m| ≤ 2*u := by
  have point (i : α) : |p i * f i - p i*m| ≤ p i*u + n*distant p f m u i := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (hp i)]
    unfold distant
    split
    · nlinarith [hp i, mul_le_mul_of_nonneg_left (hb i) (hp i)]
    · rename_i h
      rw [mul_zero,add_zero]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge h) (hp i)
  have he : (∑ i, p i*f i) - m = ∑ i, (p i*f i-p i*m) := by
    rw [sum_sub_distrib, ← sum_mul, hs, one_mul]
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => point i)).trans ?_)
  rw [sum_add_distrib, ← mul_sum, ← sum_mul, hs]
  linarith

omit [Fintype β] in
/-- An inclusion law obeying pairwise overlap bounds has at most one
center at or above the indicated threshold. -/
theorem uniqueCenter (p : α → ℝ) (k : β → α → ℝ) (t b : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (h : b < 2*t) (i j : β)
    (cap : i ≠ j → ∀ x, k i x + k j x ≤ b)
    (hi : t ≤ ∑ x, p x * k i x) (hj : t ≤ ∑ x, p x * k j x) : i = j := by
  by_contra hn
  have hz : ∑ x, (p x * k i x + p x * k j x) ≤ ∑ x, p x*b := by
    refine sum_le_sum fun x _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (cap hn x) (hp x)
  rw [sum_add_distrib, ← sum_mul, hs] at hz
  linarith

omit [Fintype α] [Fintype β] in
/-- Two caps are simultaneously controlled by size plus their common
symbols, for arbitrary subsets of the ground set. -/
theorem twoCaps (I A B : Finset α) :
    (I ∩ A).card + (I ∩ B).card ≤ I.card + (A ∩ B).card := by
  rw [← card_union_add_card_inter]
  exact Nat.add_le_add (card_le_card (union_subset inter_subset_left inter_subset_left))
    (card_le_card (inter_subset_inter inter_subset_right inter_subset_right))

omit [Fintype α] in
theorem newElt (I J : Finset α) (h : I.card < J.card) :
    ∃ x ∈ J, x ∉ I := by
  by_contra! he
  exact (not_le.mpr h) (card_le_card he)

omit [Fintype α] [Fintype β] in
theorem capExchange (A : β → Finset α) (n t h : ℕ)
    (sep : n+h < t+t) (cap : ∀ i j, i ≠ j → (A i ∩ A j).card ≤ h)
    (I J : Finset α) (lt : I.card < J.card) (le : J.card ≤ n)
    (hi : ∀ i, (I ∩ A i).card ≤ t) (hj : ∀ i, (J ∩ A i).card ≤ t) :
    ∃ x ∈ J, x ∉ I ∧ (insert x I).card ≤ n ∧
      ∀ i, (insert x I ∩ A i).card ≤ t := by
  have pick : ∃ x ∈ J, x ∉ I ∧ ∀ i, (I ∩ A i).card = t → x ∉ A i := by
    by_cases tight : ∃ i, (I ∩ A i).card = t
    · obtain ⟨i,hi'⟩ := tight
      have gt : (I \ A i).card < (J \ A i).card := by
        have ha := card_sdiff_add_card_inter I (A i)
        have hb := card_sdiff_add_card_inter J (A i)
        have hc := hj i
        omega
      obtain ⟨x,hx,hn⟩ := newElt _ _ gt
      obtain ⟨hx',ha⟩ := mem_sdiff.mp hx
      refine ⟨x,hx',fun hx => hn (mem_sdiff.mpr ⟨hx,ha⟩),?_⟩
      intro j ht
      by_cases eq : i = j
      · exact eq ▸ ha
      have hcap := cap i j eq
      have bound := twoCaps I (A i) (A j)
      omega
    · obtain ⟨x,hx,hn⟩ := newElt I J lt
      exact ⟨x,hx,hn,fun i h => (tight ⟨i,h⟩).elim⟩
  obtain ⟨x,hx,hn,ha⟩ := pick
  refine ⟨x,hx,hn,(card_insert_le x I).trans (by omega),?_⟩
  intro i
  by_cases tight : (I ∩ A i).card = t
  · have eq : insert x I ∩ A i ⊆ I ∩ A i := by
      intro y hy
      obtain ⟨hy',hyA⟩ := mem_inter.mp hy
      rcases mem_insert.mp hy' with h|h
      · subst y
        exact (ha i tight hyA).elim
      exact mem_inter.mpr ⟨h,hyA⟩
    exact (card_le_card eq).trans (hi i)
  have he : insert x I ∩ A i ⊆ insert x (I ∩ A i) := by
    rw [insert_inter_distrib]
    exact inter_subset_inter (Subset.refl _) (subset_insert _ _)
  have hs := (card_le_card he).trans (card_insert_le x (I ∩ A i))
  have hs' := hi i
  omega

end
end Study022
