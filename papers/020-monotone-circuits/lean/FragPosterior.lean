import FragBasic
import Mathlib.Algebra.BigOperators.Field

/-! A finite posterior kernel with order conditioning and discarded pairs. -/

noncomputable section
namespace Frag
open Finset
variable {I : Type*} [Fintype I] {z : I → ℝ} {f : I → ℝ} {b e t : ℝ}

def cdf (z f : I → ℝ) (i : I) := ∑ k, if f k ≤ f i then z k else 0

/-- Handles tied scores without an atomlessness assumption. -/
theorem cdf_small (hn : ∀ i, 0 ≤ z i) (f : I → ℝ) (ht : 0 ≤ t) :
    (∑ i, if cdf z f i < t then z i else 0) ≤ t := by
  let S := univ.filter (fun i => cdf z f i < t)
  by_cases hs : S.Nonempty
  · obtain ⟨i, hi, hmax⟩ := S.exists_max_image f hs
    refine le_trans ?_ (mem_filter.mp hi).2.le
    conv_rhs => unfold cdf
    refine sum_le_sum fun k _ => ?_
    by_cases h : cdf z f k < t
    · rw [if_pos h, if_pos (hmax _ (mem_filter.mpr ⟨mem_univ _, h⟩))]
    · rw [if_neg h]
      split <;> simp [hn]
  · have h (i : I) : ¬cdf z f i < t :=
      fun hi => hs ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    simpa [h] using ht

/-- With constant scores there is no loss from order conditioning. -/
def OrderCost (f : I → ℝ) (b e : ℝ) : Prop :=
  b ≤ e ∨ (b = 1 ∧ e = 0 ∧ ∀ i k, f i = f k)

omit [Fintype I] in
theorem OrderCost.nn (ho : OrderCost f b e) (hb : 0 < b) : 0 ≤ e :=
  ho.elim (fun h => hb.le.trans h) (fun h => h.2.1.symm ▸ le_rfl)

theorem OrderCost.small (ho : OrderCost f b e) (hn : ∀ i, 0 ≤ z i) (hb : 0 < b) :
    (∑ i, if cdf z f i < b * ∑ k, z k then z i else 0) ≤ e * ∑ k, z k := by
  have hz : 0 ≤ ∑ k, z k := sum_nonneg fun i _ => hn i
  rcases ho with h|⟨rfl,rfl,h⟩
  · exact (cdf_small hn f (mul_nonneg hb.le hz)).trans (mul_le_mul_of_nonneg_right h hz)
  · have hh (i : I) : cdf z f i = ∑ k, z k :=
      sum_ite_of_true (fun k _ => (h k i).le) z (fun _ => 0)
    simp [hh]

variable {ok : I → I → Prop} [∀ i k, Decidable (ok i k)]

/-- Split the planted mass amongst posterior choices with at most its score.
Discard large intersections after conditioning. -/
def post (z f : I → ℝ) (b : ℝ) (ok : I → I → Prop)
    [∀ i k, Decidable (ok i k)] (i k : I) :=
  if b * ∑ a, z a ≤ cdf z f i ∧ f k ≤ f i ∧ ok i k then
    z k / cdf z f i else 0

theorem cdf_nn (hn : ∀ i, 0 ≤ z i) (f : I → ℝ) (i : I) : 0 ≤ cdf z f i :=
  sum_nonneg fun k _ => by split <;> simp [hn]

theorem post_nn (hn : ∀ i, 0 ≤ z i) (i k : I) : 0 ≤ post z f b ok i k := by
  unfold post
  split
  · exact div_nonneg (hn _) (cdf_nn hn _ _)
  · exact le_rfl

theorem post_pos {i k : I} (h : 0 < post z f b ok i k) (hn : ∀ i, 0 ≤ z i) :
    0 < z k ∧ f k ≤ f i ∧ ok i k := by
  unfold post at h
  split at h
  · rename_i h'
    refine ⟨(hn k).lt_of_ne (fun he => ?_), h'.2⟩
    rw [← he, zero_div] at h
    exact lt_irrefl _ h
  · exact False.elim (lt_irrefl _ h)

theorem post_sum (hn : ∀ i, 0 ≤ z i) (i : I) :
    (∑ k, post z f b ok i k) ≤ 1 := by
  calc
    _ ≤ ∑ k, (if f k ≤ f i then z k else 0) / cdf z f i := by
      refine sum_le_sum fun k _ => ?_
      unfold post
      split
      · rename_i h
        rw [if_pos h.2.1]
      · exact div_nonneg (by split <;> simp [hn]) (cdf_nn hn _ _)
    _ = cdf z f i / cdf z f i := by rw [← sum_div]; rfl
    _ ≤ 1 := div_self_le_one _

theorem post_col (hn : ∀ i, 0 ≤ z i) (hb : 0 < b) (k : I) :
    (∑ i, z i * post z f b ok i k) ≤ b⁻¹ * z k := by
  have hz : 0 ≤ ∑ a, z a := sum_nonneg fun i _ => hn i
  rcases hz.eq_or_lt with h|h
  · have h0 (i : I) : z i = 0 := le_antisymm
      ((single_le_sum (f := z) (fun a _ => hn a) (mem_univ i)).trans h.ge) (hn i)
    simp [h0]
  have hpos := mul_pos hb h
  calc
    _ ≤ ∑ i, z i * (z k / (b * ∑ a, z a)) := by
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hn i)
      unfold post
      split
      · rename_i ha
        exact div_le_div_of_nonneg_left (hn k) hpos ha.1
      · exact div_nonneg (hn _) hpos.le
    _ = _ := by rw [← sum_mul]; field_simp; ring

def bad (z : I → ℝ) (ok : I → I → Prop) [∀ i k, Decidable (ok i k)] :=
  ∑ i, ∑ k, if ok i k then 0 else z i * z k

theorem post_loss (hn : ∀ i, 0 ≤ z i) (ho : OrderCost f b e) (hb : 0 < b)
    (ht : 0 < t) :
    (∑ i, z i * (1 - ∑ k, post z f b ok i k)) ≤
      e * (∑ i, z i) + t + (b*t)⁻¹ * bad z ok := by
  have hz : 0 ≤ ∑ a, z a := sum_nonneg fun i _ => hn i
  by_cases h : (∑ a, z a) < t
  · have ha : 0 ≤ bad z ok := sum_nonneg fun i _ => sum_nonneg fun k _ => by
      split
      · exact le_rfl
      · exact mul_nonneg (hn i) (hn k)
    refine le_trans (b := ∑ a, z a) (sum_le_sum fun i _ => ?_) ?_
    · have hp : 0 ≤ ∑ k, post z f b ok i k := sum_nonneg fun k _ => post_nn hn i k
      exact mul_le_of_le_one_right (hn i) (sub_le_self _ hp)
    · exact h.le.trans ((le_add_of_nonneg_left (mul_nonneg (ho.nn hb) hz)).trans
        (le_add_of_nonneg_right (by positivity)))
  have hb' := mul_pos hb ht
  refine le_trans (b := (∑ i, if cdf z f i < b * ∑ k, z k then z i else 0)
    + (b*t)⁻¹ * bad z ok) ?_ (add_le_add ?_ le_rfl)
  · unfold bad
    rw [mul_sum _ _ (b*t)⁻¹, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : cdf z f i < b * ∑ k, z k
    · rw [if_pos hi]
      have hp : 0 ≤ ∑ k, post z f b ok i k := sum_nonneg fun k _ => post_nn hn i k
      refine (mul_le_of_le_one_right (hn i) (sub_le_self _ hp)).trans
        (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hb'.le) ?_))
      exact sum_nonneg fun k _ => by split <;> simp [mul_nonneg (hn i) (hn k)]
    rw [if_neg hi, zero_add]
    have hci : b*t ≤ cdf z f i :=
      (mul_le_mul_of_nonneg_left (le_of_not_gt h) hb.le).trans (le_of_not_gt hi)
    have hc := hb'.trans_le hci
    have hc' : (∑ k, (if f k ≤ f i then z k else 0) / cdf z f i) = 1 := by
      rw [← sum_div]; exact div_self hc.ne'
    rw [← hc', ← sum_sub_distrib, mul_sum _ _ (z i), mul_sum _ _ (b*t)⁻¹]
    refine sum_le_sum fun k _ => ?_
    unfold post
    simp only [le_of_not_gt hi, true_and]
    by_cases hk : ok i k
    · simp [hk, ite_div]
    · simp only [hk, and_false, if_false, sub_zero]
      rw [mul_div_assoc', inv_mul_eq_div]
      exact div_le_div₀ (mul_nonneg (hn i) (hn k)) (mul_le_mul_of_nonneg_left
          (by split <;> simp [hn]) (hn i)) hb' hci
  · exact (ho.small hn hb).trans (le_add_of_nonneg_right ht.le)

end Frag
