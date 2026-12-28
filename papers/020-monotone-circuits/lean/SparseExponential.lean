import SparsePack

/-! One observation against a fixed matching. Avoidance on all
submatchings gives a product bound directly, with no tail approximation. -/
noncomputable section
namespace Sparse
open Finset
open Real (exp log)
variable {V : Type*} [Fintype V] [DecidableEq V]
  {p t L d : ℝ} {μ : Law (Finset V)} {u : ℕ}

def Avoids (μ : Law (Finset V)) (d : ℝ) (u : ℕ) :=
  ∀ M, Matching u M → μ.prob (avoid id M) ≤ d^M.card

omit [Fintype V] [DecidableEq V] in
theorem Matching.sub {M N : Finset (Finset V)} (hm : Matching u M) (h : N ⊆ M) :
    Matching u N := ⟨fun _ hf => hm.1 _ (h hf),fun _ hf _ hg => hm.2 _ (h hf) _ (h hg)⟩

theorem exp_support (x y : ℝ) : exp x + (y-x)*exp x ≤ exp y := by
  have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,sub_add_cancel] at hh
  linarith

theorem avoidance_exp (hd : Avoids μ d u) (M) (hm : Matching u M) (L : ℝ) :
    μ.E (fun y => ∏ F ∈ M, ((if F ⊆ y then 0 else 1) + exp (-L))) ≤
      (d + exp (-L))^M.card := by
  classical
  have hh (y : Finset V) :
      (∏ F ∈ M, ((if F ⊆ y then 0 else 1) + exp (-L))) =
      ∑ S ∈ M.powerset, (exp (-L))^(M \ S).card * (if avoid id S y then 1 else 0) := by
    rw [prod_add]
    refine sum_congr rfl fun S _ => ?_
    have he (F : Finset V) : (if F ⊆ y then (0:ℝ) else 1) = if ¬ F ⊆ y then 1 else 0 := by
      by_cases h : F ⊆ y <;> simp [h]
    simp_rw [he]
    rw [prod_boole,prod_const,mul_comm]
    simp [avoid]
  simp_rw [hh]
  rw [μ.sum,← Frag.binom M d (exp (-L))]
  refine sum_le_sum fun S hS => ?_
  rw [μ.mul,mul_comm _ (exp (-L)^_)]
  exact mul_le_mul_of_nonneg_left (hd _ (hm.sub (mem_powerset.mp hS))) (by positivity)

namespace Tilt
variable (A : Tilt p μ)

def raw (L : ℝ) (M : Finset (Finset V)) (x : Finset V) :=
  ∑ F ∈ M, -L * ratio A.f F x

def tested (t L : ℝ) (M : Finset (Finset V)) (x : Finset V) :=
  ∑ F ∈ M, -L * A.b t F x

theorem raw_exp (hL : 0 ≤ L) (hd : Avoids μ d u) (M) (hm : Matching u M) :
    (∑ x, col A.mat x * exp (A.raw L M x)) ≤ (d + exp (-L))^M.card := by
  apply le_trans _ (avoidance_exp hd M hm L)
  rw [μ.expand]
  unfold col
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_le_sum fun y _ => ?_
  rw [← A.plan.row,sum_mul]
  refine sum_le_sum fun x _ => ?_
  rcases (A.plan.nn y x).eq_or_lt with he | hp
  · rw [← he,zero_mul,zero_mul]
  apply mul_le_mul_of_nonneg_left _ hp.le
  unfold raw
  rw [Real.exp_sum]
  apply prod_le_prod (fun _ _ => (Real.exp_pos _).le)
  intro F _
  by_cases hs : F ⊆ y
  · rw [if_pos hs,zero_add,f,ratio_eq A.plan (ber_pos A.hp A.hp1) A.opt hp hs,mul_one]
  rw [if_neg hs]
  apply le_trans _ (le_add_of_nonneg_right (Real.exp_pos _).le)
  rw [Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL)
    (ratio_le A.plan (ber_pos A.hp A.hp1) A.opt _ _).1

theorem transfer_matching (ht : 0 < t) (ht1 : t < 1) (L : ℝ)
    (M : Finset (Finset V)) (F : Finset V → ℝ) :
    (∑ x, col A.mat x * A.raw L M x * thin t x F) =
      A.avg t (fun w => A.tested t L M w * F w) := by
  calc
    _ = ∑ T ∈ M, -L * (∑ x, col A.mat x * ratio A.f T x * thin t x F) := by
      unfold raw
      simp only [mul_sum,sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = _ := by
      simp_rw [A.transfer ht ht1]
      unfold avg thin tested
      simp only [mul_sum,sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- Jensen on the posterior via a tangent line. -/
theorem tested_exp (ht : 0 < t) (ht1 : t < 1)
    (hL : 0 ≤ L) (hd : Avoids μ d u) (M) (hm : Matching u M) :
    (∑ w, A.weight t w * exp (A.tested t L M w)) ≤ (d + exp (-L))^M.card := by
  let G := fun w => exp (A.tested t L M w)
  let H := fun w => A.tested t L M w * G w
  have h (x) : thin t x G + A.raw L M x * thin t x G - thin t x H ≤ exp (A.raw L M x) := by
    have hh := thin_mono ht ht1 x (F:=fun w => G w + A.raw L M x * G w - H w)
      (G:=fun _ => exp (A.raw L M x)) (fun w _ => by
        simpa only [G,H,sub_mul,← add_sub_assoc] using
          exp_support (A.tested t L M w) (A.raw L M x))
    rw [thin_const] at hh
    simp only [thin,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,
      mul_left_comm _ (A.raw L M x),← mul_sum] at hh
    exact hh
  have hh := sum_le_sum (s:=univ) (fun x _ => mul_le_mul_of_nonneg_left (h x) (A.plan.col_nn x))
  simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,← mul_assoc] at hh
  rw [A.transfer_matching ht ht1] at hh
  change A.avg t G + A.avg t H - A.avg t H ≤ _ at hh
  rw [add_sub_cancel_right,A.avg_eq ht ht1] at hh
  exact hh.trans (A.raw_exp hL hd M hm)

end Tilt
end Sparse
