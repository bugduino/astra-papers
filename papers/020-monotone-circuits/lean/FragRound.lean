import FragEnergy

/-! A complete planting round, including both tag marginals. -/
noncomputable section
namespace Frag
open Finset
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
  {D : I → Finset V} {μ f : I → ℝ} {p R b e : ℝ} {j : ℕ}

def posterior (μ : I → ℝ) (D : I → Finset V) (p : ℝ) (f : I → ℝ)
    (b : ℝ) (j : ℕ) (U : Finset V) := post (wt μ D p U) f b
      (fun i k => (D i ∩ D k).card ≤ j / 2)

def step (μ : I → ℝ) (D : I → Finset V) (p : ℝ) (f : I → ℝ)
    (b : ℝ) (j : ℕ) (B : Finset V) (a : I × I) :=
  μ a.1 * posterior μ D p f b j (B ∪ D a.1) a.1 a.2

omit [Fintype V] in
lemma step_nn (h : Cap R μ D) (hp : 0 < p) (B : Finset V) (a : I × I) :
    0 ≤ step μ D p f b j B a :=
  mul_nonneg (h.nn _) (post_nn (wt_nn h hp _) _ _)

omit [Fintype V] in
lemma step_pos (h : Cap R μ D) (hp : 0 < p) {B : Finset V} {a : I × I}
    (ha : 0 < step μ D p f b j B a) :
    0 < μ a.1 ∧ 0 < μ a.2 ∧ f a.2 ≤ f a.1 ∧
    D a.2 ⊆ B ∪ D a.1 ∧ (D a.1 ∩ D a.2).card ≤ j/2 := by
  have ha1 := pos_of_mul_pos_left ha (post_nn (wt_nn h hp _) _ _)
  have ha2 := pos_of_mul_pos_right ha (h.nn _)
  obtain ⟨hw,hf,hj⟩ := post_pos ha2 (wt_nn h hp _)
  refine ⟨ha1, pos_of_mul_pos_left hw (like_nn hp.le _ _), hf, ?_, hj⟩
  by_contra hn
  simp [wt, like, hn] at hw

omit [Fintype V] in
lemma step_row (h : Cap R μ D) (hp : 0 < p) (B : Finset V) {g : I → ℝ} (hg : ∀ i, 0 ≤ g i) :
    (∑ a, step μ D p f b j B a * g a.1) ≤ ∑ i, μ i * g i := by
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => ?_
  simp only [step, ← sum_mul, ← mul_sum]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (h.nn i) (post_sum (wt_nn h hp _) i)) (hg i)

lemma step_col (h : Cap R μ D) (hp : 0 < p) (h1 : p ≤ 1) (hb : 0 < b) (k : I) :
    (∑ B, ber p B * ∑ i, step μ D p f b j B (i,k)) ≤ b⁻¹ * μ k := by
  simp only [step, mul_sum]
  rw [sum_comm]
  have hw (i : I) := plant_weight hp μ D i (fun U => posterior μ D p f b j U i k)
  simp_rw [hw]
  rw [sum_comm]
  calc
    _ ≤ ∑ U, ber p U * (b⁻¹ * wt μ D p U k) := by
      refine sum_le_sum fun U _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (post_col (wt_nn h hp _) hb _) (ber_nn hp.le h1 _)
    _ = _ := by
      simp_rw [mul_left_comm (ber p _) b⁻¹]
      rw [← mul_sum, wt_integral hp]

lemma step_col_test (h : Cap R μ D) (hp : 0 < p) (h1 : p ≤ 1) (hb : 0 < b)
    {g : I → ℝ} (hg : ∀ i, 0 ≤ g i) :
    (∑ B, ber p B * ∑ a, step μ D p f b j B a * g a.2) ≤ b⁻¹ * ∑ i, μ i * g i := by
  simp only [Fintype.sum_prod_type, mul_sum]
  rw [sum_comm]
  conv_lhs => arg 2; ext; rw [sum_comm]
  rw [sum_comm]
  refine sum_le_sum fun k _ => ?_
  rw [sum_comm]
  simp only [← mul_assoc, ← sum_mul, ← mul_sum]
  exact mul_le_mul_of_nonneg_right (step_col h hp h1 hb k) (hg k)

/-- Mean mass lost per round. Score sorting has cost e, and increases the
second intersection-loss term by the inverse of the score threshold b. -/
lemma round_loss (h : Cap R μ D) (hp : 0 < p) (h1 : p ≤ 1) (hR : 0 < R)
    (hpr : (2:ℝ)^24 ≤ p * R) (hj : ∀ i, 0 < μ i → (D i).card ≤ j)
    (ho : OrderCost f b e) (hb : 0 < b) :
    (∑ B, ber p B * ((∑ i, μ i) - ∑ a, step μ D p f b j B a)) ≤
      e + (tiny (5*j) + b⁻¹ * tiny (6*j)) := by
  let t := tiny (5*j)
  let badAt (U : Finset V) := bad (wt μ D p U)
    (fun i k => (D i ∩ D k).card ≤ j/2)
  have eq (B : Finset V) : (∑ i, μ i) - (∑ a, step μ D p f b j B a) =
      ∑ i, μ i * (1 - ∑ k, posterior μ D p f b j (B ∪ D i) i k) := by
    rw [Fintype.sum_prod_type]
    simp only [step, mul_sub, mul_one, sum_sub_distrib, mul_sum]
  have hwt : (∑ U, ber p U * ∑ i, wt μ D p U i) = ∑ i, μ i := by
    simp_rw [mul_sum]
    rw [sum_comm]
    simp only [wt_integral hp]
  calc
    _ = ∑ U, ber p U * ∑ i, wt μ D p U i * (1 - ∑ k, posterior μ D p f b j U i k) := by
      simp only [eq, mul_sum _ _ (ber p _)]
      rw [sum_comm, sum_comm (s := (univ : Finset (Finset V)))]
      exact sum_congr rfl fun i _ =>
        plant_weight hp μ D i (fun U => 1 - ∑ k, posterior μ D p f b j U i k)
    _ ≤ ∑ U, ber p U * (e * (∑ i, wt μ D p U i) + t + (b*t)⁻¹ * badAt U) :=
      sum_le_sum fun U _ => mul_le_mul_of_nonneg_left
        (post_loss (wt_nn h hp _) ho hb (tiny_pos _)) (ber_nn hp.le h1 _)
    _ ≤ _ := by
      simp only [mul_add, sum_add_distrib, mul_left_comm (ber p _) e,
        mul_left_comm (ber p _) (b*t)⁻¹]
      rw [← mul_sum _ _ e, hwt, ← sum_mul, ber_sum, one_mul, ← mul_sum _ _ (b*t)⁻¹, add_assoc]
      refine add_le_add (mul_le_of_le_one_right (ho.nn hb) h.mass) (add_le_add le_rfl ?_)
      have ht : 0 < t := tiny_pos _
      refine (mul_le_mul_of_nonneg_left (energy h hp hR hpr hj) (by positivity : 0 ≤ (b*t)⁻¹)).trans ?_
      rw [show 11*j = 5*j + 6*j by omega, tiny_add, mul_inv]
      change _ * _ * (t * _) ≤ _
      exact le_of_eq (by field_simp; ring)

end Frag
