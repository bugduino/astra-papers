import SparseSharingCost

/-! Absorption and the explicit bound on the number of selected vertices.
The exponential sum replaces the maximum statistic and its tail estimate. -/
noncomputable section
namespace Sparse
open Finset
open Real (log exp)
variable {V : Type*} [Fintype V] [LinearOrder V]
  {p θ L a d l σ τ N δ W : ℝ} {μ : Law (Finset V)} {r u Q : ℕ}

def factor (u Q : ℕ) (θ a : ℝ) :=
  4 * (u:ℝ) * (u+1) * Q^u / (a * (2*θ)^u)

structure Compare (a L σ θ : ℝ) (r u Q : ℕ) : Prop where
  ha : 0 < a
  hL : 0 ≤ L
  hs : 4*σ*L ≤ a
  hr : 0 < r
  hθ : r*(2*θ) < 1
  hq : 1 < Q
  hu : 0 < u
  absorb : 8*(u:ℝ)^2*(u+1) ≤ a* (2*θ)^u * Q

theorem factor_pos (hc : Compare a L σ θ r u Q) (hθ : 0 < θ) : 0 < factor u Q θ a := by
  have ha := hc.ha
  have hu := hc.hu
  have hq : 0 < Q := by linarith [hc.hq]
  unfold factor
  positivity

theorem absorb (hc : Compare a L σ θ r u Q) (hθ : 0 < θ) (m j k : ℕ)
    (hs : k * Q ≤ u^2*(u+1)*j) (hm : m ≤ u*(u+1)*Q^u*j) :
    (m:ℝ)/factor u Q θ a ≤
      (j:ℝ)*r*(2*θ)^u*(a-2*σ*L) - fee r r*k := by
  have hr : (1:ℝ) ≤ r := by exact_mod_cast hc.hr
  have hq : (0:ℝ) < Q := by exact_mod_cast (show 0 < Q by linarith [hc.hq])
  have ha := hc.ha
  have hu := hc.hu
  have hp := factor_pos hc hθ
  have hcost : fee r r*k ≤ (j:ℝ)*r*(2*θ)^u*(a/4) := by
    have hh : (k:ℝ) * Q ≤ (u:ℝ)^2*(u+1)*j := by exact_mod_cast hs
    have hfee : fee r r ≤ 2*(r:ℝ) := by
      unfold fee
      have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
      nlinarith
    apply (mul_le_mul_of_nonneg_right hfee (Nat.cast_nonneg k)).trans
    apply le_of_mul_le_mul_right _ hq
    have he := mul_le_mul_of_nonneg_right hc.absorb (Nat.cast_nonneg j)
    linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg r),
      mul_le_mul_of_nonneg_left he (Nat.cast_nonneg r)]
  have he : (m:ℝ)/factor u Q θ a ≤ j*(2*θ)^u*(a/4) := by
    rw [div_le_iff₀ hp]
    have hm' : (m:ℝ) ≤ u*((u:ℝ)+1)*(Q:ℝ)^u*j := by exact_mod_cast hm
    refine hm'.trans (le_of_eq ?_)
    unfold factor
    field_simp
    ring
  refine he.trans ?_
  have h' := mul_le_mul_of_nonneg_left hc.hs (show 0 ≤ (j:ℝ)*r*(2*θ)^u by positivity)
  have hh := mul_le_mul_of_nonneg_right hr (show 0 ≤ (j:ℝ)*(2*θ)^u*a by positivity)
  linarith

namespace Tilt
variable (A : Tilt p μ)

theorem chosen_price (h : Rates θ l σ τ)
    (hcore : CoreRates (2*l) (2*θ) (remain (2*θ) (l/θ)) N δ τ σ W u)
    (hn : Fintype.card V ≤ N) (hc : Compare a L σ θ r u Q)
    (R : Repetitions V r (p/2) (2*θ))
    (K) (hk : 0 < A.weight (1/2) K) :
    ((A.chosen θ l σ τ K).card : ℝ) / factor u Q θ a +
      r * thin (2*θ) K (A.drift θ) ≤
      (R.kernel K).E (A.receipt θ r L a u) := by
  obtain ⟨D⟩ := A.pack_exists h hcore hn hc.hq K
  have hscore := D.score_mean h R hc.hL (by linarith [hc.hs,hc.ha] : 0 ≤ a-2*σ*L)
  have hcost := absorb hc h.θpos _ _ _ D.small D.many
  exact le_trans (add_le_add (hcost.trans (sub_le_sub hscore le_rfl)) le_rfl)
    (A.shared_price h R hk D.T D.sub r L a u)

theorem count_bound (h : Rates θ l σ τ)
    (hcore : CoreRates (2*l) (2*θ) (remain (2*θ) (l/θ)) N δ τ σ W u)
    (hn : Fintype.card V ≤ N) (hc : Compare a L σ θ r u Q)
    (hd : Avoids μ d u) (hd' : 0 ≤ d) :
    A.count θ l σ τ ≤ factor u Q θ a * (A.cost + penaltyCost V r d L a r u) := by
  obtain ⟨R⟩ := repetitions_exist V (mul_pos half_pos A.hp) (show (1:ℝ)/2*p < 1 by linarith [A.hp1])
    h.θ₂pos h.θ₂lt hc.hr hc.hθ
  rw [show (1:ℝ)/2*p = p/2 by ring] at R
  have hh (K : Finset V) :
      A.weight (1/2) K * (((A.chosen θ l σ τ K).card : ℝ) / factor u Q θ a +
        r * thin (2*θ) K (A.drift θ)) ≤
      A.weight (1/2) K * (R.kernel K).E (A.receipt θ r L a u) := by
    rcases (A.weight_nn half_pos half_lt K).eq_or_lt with he | hp
    · rw [← he,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (A.chosen_price h hcore hn hc R K hp) hp.le
  have htotal := A.total_price h.θpos h.θlt R hc.hL hd hd' a r
  rw [A.avg_eq half_pos half_lt] at htotal
  have hsum := (sum_le_sum (s:=univ) (fun K _ => hh K)).trans htotal
  have hnn := A.drift_nn h
  rw [A.avg_eq half_pos half_lt] at hnn
  have hh' := mul_nonneg (Nat.cast_nonneg r : (0:ℝ) ≤ _) hnn
  simp only [mul_add,sum_add_distrib,div_eq_mul_inv,← mul_assoc,← sum_mul] at hsum
  rw [mul_comm,← div_le_iff₀ (factor_pos hc h.θpos),count,A.avg_eq half_pos half_lt,div_eq_mul_inv]
  rw [mul_sum] at hh'
  simp only [← mul_assoc, mul_comm (r:ℝ) (A.weight (1/2) _)] at hh'
  simp only [div_eq_mul_inv] at hh' ⊢
  linarith

end Tilt
end Sparse
