import FragMixedBill
import FragConvolve

/-! Hitting a matching with some endpoints prescribed (Section 9).
A joint code for all sizes in a round avoids a further sum over the
numbers of pairs and singletons. -/
noncomputable section
namespace Frag.Mixed
open Finset
open scoped Classical
variable {V X : Type*} [Fintype V] [DecidableEq V] [Fintype X] {μ : X → ℝ}
  {F : X → Parts V} {r s p u q : ℝ} {K j : ℕ}

def Hits (F : X → Parts V) (μ : X → ℝ) (W : Finset V) :=
  ∃ i, 0 < μ i ∧ ∀ e ∈ F i, ¬ Disjoint e W

omit [Fintype V] in
lemma completes {Z W : Finset V}
    (h : Hits (fun x => res μ F x Z) (keep μ F j Z) W) : Hits F μ (Z ∪ W) := by
  obtain ⟨x,hx,h⟩ := h
  refine ⟨_,(choose_spec (keep_pos hx).1 F Z).1,fun e he hd => ?_⟩
  exact h e (mem_filter.mpr ⟨he,hd.mono_right subset_union_left⟩)
    (hd.mono_right subset_union_right)

omit [Fintype V] [DecidableEq V] in
lemma Family.mass_le (h : Family r s j μ F) : ∑ i, μ i ≤ 1 := by
  have he : Valid (∅ : Parts V) := ⟨by simp,by simp⟩
  simpa [mass] using h.cap ∅ he

def risk (u : ℝ) (j : ℕ) := (u - u^(j+1))/(1-u)

lemma risk_step (hu : 0 < u) (h1 : u < 1) (hj : 0 < j) :
    u^(j/2+1) + risk u (j/2) ≤ risk u j := by
  have hh := pow_le_pow_of_le_one hu.le h1.le (show j/2+1+1 ≤ j+1 by omega)
  rw [pow_succ _ (j/2+1)] at hh
  unfold risk
  have hpos := sub_pos.mpr h1
  rw [← le_sub_iff_add_le,← sub_div,le_div_iff₀ hpos]
  linarith

lemma iterations (n : ℕ) (h : Family r s j μ F) (hr : Rates K r s p u)
    (hjk : j ≤ K) (hj : j < 2^n) (hq : (n:ℝ) * p ≤ q) (hq1 : q ≤ 1) :
    (∑ i, μ i) - mass (ber q) (Hits F μ) ≤ risk u j := by
  have hp := hr.ppos
  induction n generalizing μ F j q with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    have hq0 : 0 ≤ q := by simpa using hq
    have he : risk u j = 0 := by simp [risk,hj0]
    rw [he,sub_nonpos]
    by_cases hm : 0 < ∑ i, μ i
    · obtain ⟨x,hx⟩ := pos_sum hm
      have hh : F x = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero ((h.size x hx).trans hj0.le))
      have ha (W : Finset V) : Hits F μ W := ⟨x,hx,by simp [hh]⟩
      simpa only [mass,ha,if_true,ber_sum] using h.mass_le
    · exact (le_of_not_gt hm).trans (mass_nn (ber_nn hq0 hq1) _)
  | succ n ih =>
    rw [Nat.cast_succ] at hq
    obtain ⟨hp1,q',hq0,hq1',hn,rfl⟩ := split_rate hp hq1 hq
    rw [pow_succ] at hj
    have hh : (∑ Z, ber p Z * ((∑ i, keep μ F j Z i) -
        ∑ W, ber q' W * ind (Hits F μ) (Z ∪ W))) ≤ risk u (j/2) := by
      refine le_trans (b := ∑ Z : Finset V, ber p Z * risk u (j/2)) ?_
        (by rw [← sum_mul,ber_sum,one_mul])
      refine sum_le_sum fun Z _ => mul_le_mul_of_nonneg_left ?_ (ber_nn hp.le hp1 Z)
      refine le_trans (sub_le_sub_left ?_ _) (ih (h.next Z) (by omega) (by omega) hn hq1')
      rw [← show mass (ber q') (fun W => Hits F μ (Z ∪ W)) =
        ∑ W, ber q' W * ind (Hits F μ) (Z ∪ W) from mass_ind _ _]
      exact mass_subset (ber_nn hq0 hq1') fun _ _ h => completes h
    have hl := round_loss h hr hjk
    simp only [mul_sub,sum_sub_distrib] at hl hh
    rw [← sum_mul,ber_sum,one_mul] at hl
    rw [union_test hp] at hh
    rw [mass_ind]
    by_cases hz : j = 0
    · have hkeep (Z : Finset V) (x : X) : keep μ F j Z x = μ x := by
        rcases (h.nn x).eq_or_lt with he|hx
        · simp [keep,← he]
        have hs : (res μ F x Z).card ≤ j/2 :=
          (card_le_card (choose_spec hx F Z).2.1).trans ((h.size x hx).trans (by omega))
        simp [keep,hs]
      simp only [hkeep,← sum_mul,ber_sum,one_mul] at hh
      simpa [hz] using hh
    · linarith only [hh,hl,risk_step hr.upos hr.uone (Nat.pos_of_ne_zero hz)]

theorem mixedhit (h : Family r s K μ F) (hm : ∑ i, μ i = 1) (hr : Rates K r s p u)
    (hq : (rounds K : ℝ) * p ≤ q) (hq1 : q ≤ 1) :
    fail q (Hits F μ) ≤ u/(1-u) := by
  rw [fail_mass,mass_neg,ber_sum]
  have he := iterations _ h hr le_rfl (rounds_ok K) hq hq1
  rw [hm] at he
  refine he.trans ?_
  exact div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hr.upos.le _))
    (sub_nonneg.mpr hr.uone.le)

end Frag.Mixed
