import SparseBudget
/-! Selecting vertices. Use the event of small posterior mean itself
for the core extraction. This avoids conditioning on any null prefix. -/
noncomputable section
namespace Sparse
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {p θ l σ τ : ℝ} {μ : Law (Finset V)}

structure Rates (θ l σ τ : ℝ) : Prop where
  hl : 0 < l
  hlt : l < θ
  hθ : θ < 1/2
  hσ : 0 < σ
  hσ' : σ ≤ 1/8
  hτ : 0 < τ

namespace Rates
variable (h : Rates θ l σ τ)
include h
theorem θpos : 0 < θ := h.hl.trans h.hlt
theorem θlt : θ < 1 := by linarith [h.hθ]
theorem llt : l < 1 := h.hlt.trans h.θlt
theorem θ₂pos : 0 < 2*θ := by linarith [h.θpos]
theorem θ₂lt : 2*θ < 1 := by linarith [h.hθ]
theorem l₂pos : 0 < 2*l := by linarith [h.hl]
theorem l₂lt : 2*l < 1 := by linarith [h.hlt,h.hθ]
theorem rpos : 0 < l/θ := div_pos h.hl h.θpos
theorem rlt : l/θ < 1 := (div_lt_one h.θpos).mpr h.hlt
theorem combine : 2*θ*(l/θ) = 2*l := by field_simp [h.θpos.ne']; ring
theorem combine' : θ*(l/θ) = l := mul_div_cancel₀ _ h.θpos.ne'
end Rates

theorem half_pos : (0:ℝ) < 1/2 := by norm_num
theorem half_lt : (1:ℝ)/2 < 1 := by norm_num

def cond (θ l : ℝ) (K : Finset V) (G : Finset V → ℝ) (w : Finset V) :=
  ∑ r, Frag.ber (remain (2*θ) (l/θ)) r * G (K ∩ (r ∪ w))

theorem conditional_mean (h : Rates θ l σ τ) (K : Finset V)
    (G D : Finset V → ℝ) :
    thin (2*θ) K (fun u => G u * thin (l/θ) u D) =
      ∑ w, Frag.ber (2*l) w * (cond θ l K G w * D (K ∩ w)) := by
  have hh := posterior h.θ₂pos h.θ₂lt h.rpos h.rlt
    (fun x u => G (K ∩ x) * D (K ∩ u))
  rw [h.combine] at hh
  refine Eq.trans ?_ (hh.trans ?_)
  · unfold thin
    refine sum_congr rfl fun x _ => ?_
    simp only [mul_sum]
    simp only [inter_assoc,mul_left_comm (G (K ∩ x))]
  · simp only [cond,sum_mul,mul_assoc]

namespace Tilt
variable (A : Tilt p μ)

def mean (θ l : ℝ) (K : Finset V) (v : V) :=
  cond θ l K (A.b θ {v})

def cheap (θ l σ : ℝ) (K : Finset V) (v : V) (w : Finset V) : ℝ :=
  if A.mean θ l K v w ≤ σ then 1 else 0

def freq (θ l σ : ℝ) (K : Finset V) (v : V) :=
  ∑ w, Frag.ber (2*l) w * A.cheap θ l σ K v w

def chosen (θ l σ τ : ℝ) (K : Finset V) :=
  (A.weak (1/2) K).filter (fun v => τ ≤ A.freq θ l σ K v)

theorem mean_nn (h : Rates θ l σ τ) (K) (v : V) (w) :
    0 ≤ A.mean θ l K v w := by
  have hr := remain_bounds h.θ₂pos h.θ₂lt h.rpos h.rlt
  exact sum_nonneg fun r _ =>
    mul_nonneg (ber_pos hr.1 hr.2 r).le (A.b_nn h.θpos h.θlt _ _)

theorem freq_nn (h : Rates θ l σ τ) (K) (v : V) :
    0 ≤ A.freq θ l σ K v :=
  sum_nonneg fun w _ => mul_nonneg (ber_pos h.l₂pos h.l₂lt w).le
    (by unfold cheap; split <;> norm_num)

theorem freq_le (h : Rates θ l σ τ) (K) (v : V) :
    A.freq θ l σ K v ≤ 1 := by
  rw [← Frag.ber_sum (2*l) V]
  exact sum_le_sum fun w _ => mul_le_of_le_one_right (ber_pos h.l₂pos h.l₂lt w).le
    (by unfold cheap; split <;> norm_num)

/-- A cheap posterior under a fixed K or the price of an expensive one. -/
theorem penalty (h : Rates θ l σ τ) (K) (v : V) (D : Finset V → ℝ)
    (hD : ∀ s, 0 ≤ D s ∧ D s ≤ 1) :
    thin (2*l) K D ≤ A.freq θ l σ K v +
    σ⁻¹ * thin (2*θ) K (fun u => A.b θ {v} u * thin (l/θ) u D) := by
  rw [conditional_mean h]
  unfold freq
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  rw [mul_left_comm σ⁻¹,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (ber_pos h.l₂pos h.l₂lt w).le
  unfold cheap
  change D (K ∩ w) ≤ _ + σ⁻¹ * (A.mean θ l K v w * _)
  have hs := h.hσ
  split
  · exact (hD _).2.trans (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hs.le)
      (mul_nonneg (A.mean_nn h K v w) (hD _).1)))
  · rename_i hn
    rw [zero_add,← mul_assoc]
    exact le_mul_of_one_le_left (hD _).1 ((one_le_inv_mul₀ hs).mpr ((not_le.mp hn).le))

def residual (θ l σ τ : ℝ) (K : Finset V) (v : V) :=
  (if v ∈ A.chosen θ l σ τ K then (1:ℝ) else 0) +
  τ * (if v ∈ A.weak (1/2) K then 1 else 0)

theorem selected_or_cost (h : Rates θ l σ τ) (K) (v : V) (D : Finset V → ℝ)
    (hD : ∀ s, 0 ≤ D s ∧ D s ≤ 1) (hk : 0 < A.weight (1/2) K) :
    thin (2*l) K D ≤
      8 * (A.b (1/2) {v} K * thin (2*l) K D) +
      σ⁻¹ * thin (2*θ) K (fun u => A.b θ {v} u * thin (l/θ) u D) +
      A.residual θ l σ τ K v := by
  have hd : 0 ≤ thin (2*l) K D := sum_nonneg fun w _ =>
    mul_nonneg (ber_pos h.l₂pos h.l₂lt w).le (hD _).1
  have hb := A.b_nn half_pos half_lt {v} K
  have hp := A.penalty h K v D hD
  have hn := A.freq_nn h K v
  have hr : 0 ≤ A.residual θ l σ τ K v := by
    have := h.hτ
    unfold residual; split <;> split <;> positivity
  by_cases hv : v ∈ A.weak (1/2) K
  · have hf : A.freq θ l σ K v ≤ A.residual θ l σ τ K v := by
      by_cases ht : τ ≤ A.freq θ l σ K v
      · simp only [residual,chosen,mem_filter,hv,ht,true_and,if_true,if_false,mul_one,zero_add]
        linarith [A.freq_le h K v,h.hτ]
      · simp only [residual,chosen,mem_filter,hv,ht,true_and,if_true,if_false,mul_one,zero_add]
        exact le_of_not_ge ht
    linarith [mul_nonneg hb hd]
  · have hh : 1/8 ≤ A.b (1/2) {v} K := by
      by_cases hK : v ∈ K
      · have hg : A.g (1/2) K ≠ 0 := by
          intro hzero
          simp only [weight,hzero,mul_zero,lt_self_iff_false] at hk
        rw [b,ratio,union_eq_left.mpr (singleton_subset_iff.mpr hK),div_self hg]
        norm_num
      · exact le_of_not_gt fun hlt => hv (mem_filter.mpr ⟨mem_univ _,hK,hlt.le⟩)
    have hpos : 0 ≤ thin (2*θ) K (fun u => A.b θ {v} u * thin (l/θ) u D) := by
      exact sum_nonneg fun w _ => mul_nonneg (ber_pos h.θ₂pos h.θ₂lt w).le
        (mul_nonneg (A.b_nn h.θpos h.θlt _ _) (sum_nonneg fun r _ =>
          mul_nonneg (ber_pos h.rpos h.rlt r).le (hD _).1))
    linarith [mul_le_mul_of_nonneg_right hh hd,
      mul_nonneg (inv_nonneg.mpr h.hσ.le) hpos]

end Tilt
end Sparse
