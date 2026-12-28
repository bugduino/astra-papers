import SparseRatio

/-! Variational entropy and independent exponential tests, in nats. -/
noncomputable section
namespace Sparse
open Finset
open Real (log exp)
variable {V : Type*} [Fintype V] {p t : ℝ} {μ : Law (Finset V)}

theorem log_dual {m b : ℝ} (hm : 0 ≤ m) (hb : 0 < b) (x : ℝ) :
    m*x ≤ m*log (m/b) + b*exp x - m := by
  rcases hm.eq_or_lt with he | hp
  · rw [← he,zero_mul,zero_mul,zero_add,sub_zero]
    exact (mul_pos hb (Real.exp_pos _)).le
  have hh := Real.log_le_sub_one_of_pos (div_pos (mul_pos hb (Real.exp_pos x)) hp)
  rw [Real.log_div (mul_pos hb (Real.exp_pos x)).ne' hp.ne',
    Real.log_mul hb.ne' (Real.exp_pos x).ne',Real.log_exp] at hh
  have he := mul_le_mul_of_nonneg_right hh hp.le
  rw [sub_mul (_ / m),div_mul_cancel₀ _ hp.ne'] at he
  rw [Real.log_div hp.ne' hb.ne']
  linarith

theorem kl_dual {α : Type*} [Fintype α] {m b : α → ℝ} (hm : ∀ i, 0 ≤ m i)
    (hs : ∑ i, m i = 1) (hb : ∀ i, 0 < b i) (F : α → ℝ) :
    (∑ i, m i * F i) ≤ kl m b + (∑ i, b i * exp (F i)) - 1 := by
  have hh := sum_le_sum (s:=univ) (fun i _ => log_dual (hm i) (hb i) (F i))
  rwa [sum_sub_distrib,sum_add_distrib,hs] at hh

theorem kl_nn {α : Type*} [Fintype α] {m b : α → ℝ} (hm : ∀ i, 0 ≤ m i)
    (hs : ∑ i, m i = 1) (hb : ∀ i, 0 < b i) (hb' : ∑ i, b i = 1) : 0 ≤ kl m b := by
  simpa [hb'] using kl_dual hm hs hb (fun _ => 0)

theorem Tilt.cost_nn [DecidableEq V] (A : Tilt p μ) : 0 ≤ A.cost :=
  kl_nn A.plan.col_nn A.plan.col_sum (ber_pos A.hp A.hp1) (Frag.ber_sum p V)

variable [DecidableEq V]

/-- Force one coordinate, leaving all unobserved coordinates independent. -/
theorem insert_force (hp : 0 < p) (v : V) (G : Finset V → ℝ) :
    (∑ w, Frag.ber p w * (if v ∈ w then G w else 0)) =
    p * ∑ w, Frag.ber p w * G (w ∪ {v}) := by
  rw [Frag.plant hp {v} G,mul_sum]
  refine sum_congr rfl fun w _ => ?_
  by_cases hv : v ∈ w
  · simp [hv,Frag.like]; field_simp
  · simp [hv,Frag.like]

theorem prod_ref (hp : 0 < p) (T : Finset V) (a b : V → ℝ) :
    (∑ w, Frag.ber p w * ∏ v ∈ T, (if v ∈ w then a v else b v)) =
    ∏ v ∈ T, ((1-p)*b v + p*a v) := by
  induction T using Finset.induction_on with
  | empty => simp [Frag.ber_sum]
  | @insert v T hv ih =>
    let F (w : Finset V) := ∏ i ∈ T, if i ∈ w then a i else b i
    have hi (w) : F (w ∪ {v}) = F w :=
      prod_congr rfl fun i hi => by
        have hne : i ≠ v := by rintro rfl; contradiction
        simp [hne]
    have h := insert_force hp v F
    simp_rw [hi] at h
    rw [prod_insert hv,← ih]
    calc
      _ = b v * (∑ w, Frag.ber p w * F w) +
        (a v-b v) * (∑ w, Frag.ber p w * if v ∈ w then F w else 0) := by
          rw [mul_sum,mul_sum,← sum_add_distrib]
          refine sum_congr rfl fun w _ => ?_
          rw [prod_insert hv]
          by_cases h : v ∈ w <;> simp only [F,h,if_true,if_false] <;> ring
      _ = _ := by rw [h]; unfold F; ring

theorem exp_sum_ref (hp : 0 < p) (T : Finset V) (a b : V → ℝ) :
    (∑ w, Frag.ber p w * exp (∑ v ∈ T, (if v ∈ w then a v else b v))) =
    ∏ v ∈ T, ((1-p)*exp (b v) + p*exp (a v)) := by
  simp only [Real.exp_sum,apply_ite Real.exp]
  exact prod_ref hp T (fun i => exp (a i)) (fun i => exp (b i))

theorem Tilt.dual_obs (A : Tilt p μ) (ht : 0 < t) (ht1 : t < 1)
    (F : Finset V → Finset V → ℝ) :
    (∑ x, col A.mat x * thin t x (F x)) ≤ A.cost +
      (∑ u, Frag.ber (p*t) u * (∑ w, Frag.ber (remain p t) w * exp (F (w ∪ u) u))) - 1 := by
  have hh (x : Finset V) : col A.mat x * thin t x (F x) ≤
      col A.mat x * log (col A.mat x / Frag.ber p x) +
        Frag.ber p x * thin t x (fun u => exp (F x u)) - col A.mat x := by
    have he := thin_mono ht ht1 x (fun u _ =>
      log_dual (A.plan.col_nn x) (ber_pos A.hp A.hp1 x) (F x u))
    simp only [thin,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,
      ← sum_mul,Frag.ber_sum,one_mul] at he ⊢
    convert he using 1
    · rw [mul_sum]; exact sum_congr rfl fun w _ => by ring
    · rw [mul_sum (a:=Frag.ber p x)]
      congr 2
      exact sum_congr rfl fun w _ => by ring
  have h := sum_le_sum (s:=univ) (fun x _ => hh x)
  rw [sum_sub_distrib,sum_add_distrib,A.plan.col_sum,
    posterior A.hp A.hp1 ht ht1 (fun x u => exp (F x u))] at h
  exact h

end Sparse
