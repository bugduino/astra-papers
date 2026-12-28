import SparseDual
/-! The half-mask estimate by one exponential test. Conditional on the
observation, unobserved coordinates of the reference word have product
rate r. Charge each coordinate with small posterior a score r/2 minus
its indicator in the original word. -/
noncomputable section
namespace Sparse
open Finset
open Real (log exp)
variable {V : Type*} [Fintype V] [DecidableEq V] {p t r : ℝ} {μ : Law (Finset V)}

theorem Tilt.posterior (A : Tilt p μ) (ht : 0 < t) (ht1 : t < 1)
    (F : Finset V → Finset V → ℝ) :
    (∑ x, col A.mat x * thin t x (F x)) =
      (∑ u, Frag.ber (p*t) u * (∑ w, Frag.ber (remain p t) w *
        (A.f (w ∪ u) * F (w ∪ u) u))) := by
  rw [← Sparse.posterior A.hp A.hp1 ht ht1 (fun x u => A.f x * F x u)]
  refine sum_congr rfl fun x _ => ?_
  rw [← A.f_col x]
  unfold thin
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

def charge (r : ℝ) (T x : Finset V) :=
  ∑ v ∈ T, (if v ∈ x then r/2-1 else r/2)

theorem charge_exp (hr : 0 < r) (hr' : r < 1) (T u : Finset V) (hd : Disjoint T u) :
    (∑ w, Frag.ber r w * exp (charge r T (w ∪ u))) ≤ 1 := by
  have he (w : Finset V) : charge r T (w ∪ u) = charge r T w :=
    sum_congr rfl fun v hv => by simp [disjoint_left.mp hd hv]
  simp_rw [he]
  unfold charge
  rw [exp_sum_ref hr T (fun _ => r/2-1) (fun _ => r/2),prod_const]
  apply pow_le_one₀
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hr'.le) (Real.exp_pos _).le)
      (mul_nonneg hr.le (Real.exp_pos _).le)
  · have hh : exp (-1) ≤ 1/2 := by
      rw [Real.exp_neg,← one_div,div_le_div_iff₀ (Real.exp_pos _) (by norm_num : (0:ℝ)<2)]
      linarith [Real.add_one_le_exp (1:ℝ)]
    have hk : 1 - r/2 ≤ exp (-(r/2)) := by linarith [Real.add_one_le_exp (-(r/2))]
    calc
      _ = exp (r/2) * ((1-r) + r*exp (-1)) := by rw [sub_eq_add_neg (r/2), Real.exp_add]; ring
      _ ≤ exp (r/2) * exp (-(r/2)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]

namespace Tilt
variable (A : Tilt p μ)

def weak (t : ℝ) (u : Finset V) :=
  univ.filter (fun v => v ∉ u ∧ A.b t {v} u ≤ 1/8)

theorem weak_disjoint (t : ℝ) (u : Finset V) : Disjoint (A.weak t u) u :=
  disjoint_left.mpr fun _ h => (mem_filter.mp h).2.1

theorem charge_expect (ht : 0 < t) (ht1 : t < 1) (u : Finset V) :
    (remain p t / 4) * A.g t u * (A.weak t u).card ≤
    ∑ w, Frag.ber (remain p t) w * (A.f (w ∪ u) * charge (remain p t) (A.weak t u) (w ∪ u)) := by
  let r := remain p t
  obtain ⟨hr,hr'⟩ := remain_bounds A.hp A.hp1 ht ht1
  unfold charge
  simp only [mul_sum]
  rw [sum_comm]
  conv_lhs => rw [mul_comm, ← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro v hv
  obtain ⟨hn,hb⟩ := (mem_filter.mp hv).2
  have hforce : (∑ w, Frag.ber r w * (if v ∈ w then A.f (w ∪ u) else 0)) =
      r * A.g t (u ∪ {v}) := by
    rw [insert_force hr v (fun w => A.f (w ∪ u))]
    unfold g
    simp only [union_assoc,union_comm ({v} : Finset V) u]
    rfl
  calc
    _ ≤ (r/2)*A.g t u - r * A.g t (u ∪ {v}) := by
      rw [← A.b_cancel ht ht1]
      have h := mul_le_mul_of_nonneg_left hb
        (mul_nonneg hr.le (A.g_nn ht ht1 u))
      have hh := mul_nonneg hr.le (A.g_nn ht ht1 u)
      unfold r
      linarith
    _ = _ := by
      rw [← hforce]
      unfold g
      rw [mul_sum,← sum_sub_distrib]
      exact sum_congr rfl fun w _ => by
        by_cases h : v ∈ w <;> simp [h,hn,r] <;> ring

/-- True for every thinning rate, with cost proportional to the residual
rate. The paper applies it at rate one half. -/
theorem weak_cost (ht : 0 < t) (ht1 : t < 1) :
    (remain p t / 4) * (∑ x, col A.mat x * thin t x (fun u => (A.weak t u).card)) ≤ A.cost := by
  let F (x u : Finset V) := charge (remain p t) (A.weak t u) x
  have h := A.dual_obs ht ht1 F
  have hpt := rate_prod A.hp A.hp1 ht ht1
  have hr := remain_bounds A.hp A.hp1 ht ht1
  have hex : (∑ u, Frag.ber (p*t) u * (∑ w, Frag.ber (remain p t) w *
      exp (F (w ∪ u) u))) ≤ 1 := by
    rw [← Frag.ber_sum (p*t) V]
    exact sum_le_sum fun u _ => mul_le_of_le_one_right (ber_pos hpt.1 hpt.2 u).le
      (charge_exp hr.1 hr.2 _ _ (A.weak_disjoint _ _))
  refine le_trans ?_ (h.trans (by linarith))
  rw [A.obs ht ht1,A.posterior ht ht1,mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [mul_left_comm,← mul_assoc (remain p t / 4)]
  exact mul_le_mul_of_nonneg_left (A.charge_expect ht ht1 u) (ber_pos hpt.1 hpt.2 u).le

theorem half (A : Tilt p μ) :
    (∑ x, col A.mat x * thin (1/2) x (fun u => (A.weak (1/2) u).card)) ≤
      8 * A.cost / p := by
  have h := A.weak_cost (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  have he : p/8 ≤ remain p (1/2) / 4 := by
    have hh : 0 < 1-p*(1/2) := by linarith [A.hp1]
    unfold remain
    have hpp := A.hp
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4), le_div_iff₀ hh]
    nlinarith [sq_nonneg p]
  have hn : 0 ≤ ∑ x, col A.mat x * thin (1/2) x (fun u => (A.weak (1/2) u).card) := by
    exact sum_nonneg fun x _ => mul_nonneg (A.plan.col_nn _) (sum_nonneg fun w _ =>
      mul_nonneg (ber_pos (by norm_num : (0:ℝ) < 1/2) (by norm_num) _).le (by positivity))
  rw [le_div_iff₀ A.hp]
  linarith [mul_le_mul_of_nonneg_right he hn]

end Tilt
end Sparse
