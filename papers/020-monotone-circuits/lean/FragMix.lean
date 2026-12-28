import FragRound

/-! Finite pushforwards, joint laws over the union of two independent
masks, and the geometric sum of the loss bounds. -/
noncomputable section
namespace Frag
open Finset
variable {V A I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [Fintype A]
  [DecidableEq A] {μ : I → ℝ} {p q b : ℝ} {L j : ℕ}
lemma pos_sum {Y : Type*} [Fintype Y] {g : Y → ℝ} (h : 0 < ∑ y, g y) : ∃ y, 0 < g y := by
  by_contra! h'
  exact (not_le_of_gt h) (sum_nonpos fun y _ => h' y)


def push (μ : I → ℝ) (x : I → A) (a : A) := ∑ i, if x i = a then μ i else 0

omit [Fintype A] in
lemma push_nn (hn : ∀ i, 0 ≤ μ i) (x : I → A) (a : A) : 0 ≤ push μ x a :=
  sum_nonneg fun i _ => by split <;> simp [hn]

omit [Fintype A] in
lemma push_pos {x : I → A} {a : A} (h : 0 < push μ x a) :
    ∃ i, 0 < μ i ∧ x i = a := by
  obtain ⟨i, hi⟩ := pos_sum h
  split at hi
  · exact ⟨i, hi, by assumption⟩
  · exact False.elim (lt_irrefl _ hi)

lemma push_sum (μ : I → ℝ) (x : I → A) (g : A → ℝ) :
    (∑ a, push μ x a * g a) = ∑ i, μ i * g (x i) := by
  simp only [push, sum_mul]
  rw [sum_comm]
  simp only [ite_mul, zero_mul, Fintype.sum_ite_eq]

lemma push_mass (μ : I → ℝ) (x : I → A) : (∑ a, push μ x a) = ∑ i, μ i := by
  simpa only [mul_one] using push_sum μ x (fun _ => 1)

/-- Sum out the components of a union. Each K B is already a joint law
including the second sample's probability. -/
def glue (p : ℝ) (K : Finset V → Finset V → A → ℝ) (W : Finset V) (a : A) :=
  ∑ B, ber p B * ∑ C, if B ∪ C = W then K B C a else 0

variable {K : Finset V → Finset V → A → ℝ}
omit [Fintype A] [DecidableEq A] in
lemma glue_nn (hp : 0 < p) (h1 : p ≤ 1) (hk : ∀ B C a, 0 ≤ K B C a)
    (W : Finset V) (a : A) : 0 ≤ glue p K W a := by
  refine sum_nonneg fun B _ => mul_nonneg (ber_nn hp.le h1 _) (sum_nonneg fun C _ => ?_)
  split <;> simp [hk]

omit [Fintype A] [DecidableEq A] in
lemma glue_pos (hp : 0 < p) (h1 : p ≤ 1) {W : Finset V} {a : A} (h : 0 < glue p K W a) :
    ∃ B C, 0 < K B C a ∧ B ∪ C = W := by
  obtain ⟨B,hB⟩ := pos_sum h
  obtain ⟨C,hC⟩ := pos_sum (pos_of_mul_pos_right hB (ber_nn hp.le h1 _))
  split at hC
  · exact ⟨B,C,hC,by assumption⟩
  · exact False.elim (lt_irrefl _ hC)

omit [DecidableEq A] in
lemma glue_test (p : ℝ) (K : Finset V → Finset V → A → ℝ) (W : Finset V) (g : A → ℝ) :
    (∑ a, glue p K W a * g a) =
      ∑ B, ber p B * ∑ C, if B ∪ C = W then ∑ a, K B C a * g a else 0 := by
  simp only [glue, sum_mul, mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun B _ => ?_
  rw [← mul_sum, sum_comm]
  simp [ite_mul, sum_ite_irrel]

omit [DecidableEq A] in
lemma glue_total (p : ℝ) (K : Finset V → Finset V → A → ℝ) (g : A → ℝ) :
    (∑ W, ∑ a, glue p K W a * g a) = ∑ B, ber p B * ∑ C, ∑ a, K B C a * g a := by
  simp_rw [glue_test]
  rw [sum_comm]
  refine sum_congr rfl fun B _ => ?_
  rw [← mul_sum, sum_comm]
  simp

omit [DecidableEq A] in
lemma glue_mass (p : ℝ) (K : Finset V → Finset V → A → ℝ) :
    (∑ W, ∑ a, glue p K W a) = ∑ B, ber p B * ∑ C, ∑ a, K B C a := by
  simpa only [mul_one] using glue_total p K (fun _ => 1)

omit [DecidableEq A] in
lemma glue_row (hp : 0 < p) (h1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (g : A → ℝ) (cost : Finset V → ℝ) {a : ℝ}
    (hc : ∀ B, cost B ≤ a) (hk : ∀ B C, (∑ i, K B C i * g i) ≤ ber q C * cost B)
    (W : Finset V) :
    (∑ i, glue p K W i * g i) ≤ ber (p*(1-q)+q) W * a := by
  rw [glue_test, ← union hp q W, sum_mul]
  refine sum_le_sum fun B _ => ?_
  rw [mul_assoc, sum_mul]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun C _ => ?_) (ber_nn hp.le h1 _)
  split
  · exact (hk B C).trans (mul_le_mul_of_nonneg_left (hc B) (ber_nn hq hq1 _))
  · simp

/-- Potential for losses in rounds of size strictly greater than L. -/
def tailCost (b : ℝ) (j : ℕ) := tiny (5*j)/31 + b⁻¹ * (tiny (6*j)/63)
def fee (b : ℝ) (L j : ℕ) := tailCost b L - tailCost b (max L j)

lemma tail_nonneg (hb : 0 < b) (j : ℕ) : 0 ≤ tailCost b j := by
  unfold tailCost tiny
  positivity

lemma tail_mono (hb : 0 < b) {i j : ℕ} (h : i ≤ j) :
    tailCost b j ≤ tailCost b i := by
  exact add_le_add (div_le_div_of_nonneg_right (tiny_mono (by omega)) (by norm_num))
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (tiny_mono (by omega))
      (by norm_num)) (by positivity))

lemma fee_step (hb : 0 < b) (h : L < j) :
    (tiny (5*j) + b⁻¹ * tiny (6*j)) + fee b L (j/2) ≤ fee b L j := by
  have hh : max L (j/2) ≤ j - 1 := by omega
  have h1 := tail_mono hb hh
  have h2 : tailCost b (j-1) = tiny (5*j) + b⁻¹ * tiny (6*j) + tailCost b j := by
    unfold tailCost
    rw [show 5*j = 5*(j-1) + 5 by omega, show 6*j = 6*(j-1) + 6 by omega, tiny_add, tiny_add _ 6]
    norm_num [show tiny 5 = 1/32 by norm_num [tiny], show tiny 6 = 1/64 by norm_num [tiny]]
    ring
  unfold fee
  rw [max_eq_right h.le]
  linarith

end Frag
