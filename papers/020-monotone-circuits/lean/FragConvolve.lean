import FragRetained

/-! Evolving finite measures when adding one fresh independent mask. -/
noncomputable section
namespace Frag
open Finset
open scoped Classical
variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A]
  {p q : ℝ} {K H : Finset V → Finset V → ℝ}

def conv (p : ℝ) (K : Finset V → Finset V → ℝ) (U : Finset V) :=
  ∑ A, ber p A * ∑ C, if A ∪ C = U then K A C else 0

def shifted (q : ℝ) (T U : Finset V) := ∑ C : Finset V, if C ∪ T = U then ber q C else 0

lemma shifted_nn (hq : 0 ≤ q) (hq1 : q ≤ 1) (T U : Finset V) : 0 ≤ shifted q T U :=
  sum_nonneg fun C _ => by split <;> simp [ber_nn hq hq1]

lemma conv_mono (hp : 0 ≤ p) (h1 : p ≤ 1) (h : ∀ A C, K A C ≤ H A C) (U : Finset V) :
    conv p K U ≤ conv p H U := by
  refine sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (sum_le_sum fun C _ => ?_)
    (ber_nn hp h1 A)
  split <;> simp [h]

lemma conv_add (p : ℝ) (K H : Finset V → Finset V → ℝ) (U : Finset V) :
    conv p (fun A C => K A C + H A C) U = conv p K U + conv p H U := by
  unfold conv
  rw [← sum_add_distrib]
  refine sum_congr rfl fun A _ => ?_
  rw [← mul_add,← sum_add_distrib]
  exact congrArg (ber p A * ·) (sum_congr rfl fun C _ => by split <;> simp)

lemma conv_smul (p : ℝ) (r : ℝ) (K : Finset V → Finset V → ℝ) (U : Finset V) :
    conv p (fun A C => r * K A C) U = r * conv p K U := by
  unfold conv
  rw [mul_sum _ _ r]
  refine sum_congr rfl fun A _ => ?_
  rw [mul_left_comm r, mul_sum _ _ r]
  simp [mul_ite]

lemma conv_sum (p : ℝ) (K : Finset V → Finset V → A → ℝ) (U : Finset V) (P : A → Prop) :
    mass (glue p K U) P = conv p (fun A C => mass (K A C) P) U := by
  simp only [mass_ind]
  exact glue_test p K U (ind P)

lemma conv_total (p : ℝ) (K : Finset V → Finset V → A → ℝ) (U : Finset V) :
    (∑ i, glue p K U i) = conv p (fun A C => ∑ i, K A C i) U := by
  simpa only [mul_one,conv] using glue_test p K U (fun _ => 1)

lemma conv_overall (p : ℝ) (K : Finset V → Finset V → ℝ) :
    (∑ U, conv p K U) = ∑ A, ber p A * ∑ C, K A C := by
  unfold conv
  rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  rw [← mul_sum,sum_comm]
  simp

lemma conv_ber (hp : 0 < p) (q : ℝ) (U : Finset V) :
    conv p (fun _ => ber q) U = ber (p*(1-q)+q) U := union hp q U

lemma union_test (hp : 0 < p) (q : ℝ) (g : Finset V → ℝ) :
    (∑ A, ber p A * ∑ C, ber q C * g (A ∪ C)) = ∑ W, ber (p*(1-q)+q) W * g W := by
  simp_rw [← union hp q]
  simp only [sum_mul,mul_assoc]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  rw [← mul_sum,sum_comm]
  simp [ite_mul]

lemma conv_shift_right (hp : 0 < p) (q : ℝ) (T U : Finset V) :
    conv p (fun _ => shifted q T) U = shifted (p*(1-q)+q) T U := by
  let g (W : Finset V) : ℝ := if W ∪ T = U then 1 else 0
  calc
    _ = ∑ A, ber p A * ∑ C, ber q C * g (A ∪ C) := by
      refine sum_congr rfl fun A _ => congrArg (ber p A * ·) ?_
      unfold shifted
      simp only [← sum_ite_irrel, sum_const_zero]
      have h (D : Finset V) : (if A ∪ D = U then
          ∑ C : Finset V, if C ∪ T = D then ber q C else 0 else 0) =
          ∑ C : Finset V, if C ∪ T = D then ber q C * (if A ∪ D = U then 1 else 0) else 0 := by
        by_cases he : A ∪ D = U <;> simp [he]
      simp_rw [h]
      rw [sum_comm]
      simp [g,union_assoc]
    _ = _ := by rw [union_test hp]; simp [g,shifted,mul_ite]

lemma force (hp : 0 < p) (T : Finset V) (g : Finset V → ℝ) :
    (∑ A, ber p A * (if T ⊆ A then g A else 0)) = p^T.card * ∑ A, ber p A * g (A ∪ T) := by
  rw [plant hp,mul_sum]
  refine sum_congr rfl fun A _ => ?_
  by_cases h : T ⊆ A
  · simp only [like,if_pos h]
    field_simp
  · simp [like,h]

lemma conv_shift_left (hp : 0 < p) (q : ℝ) (T U : Finset V) :
    conv p (fun A C => if T ⊆ A then ber q C else 0) U =
      p^T.card * shifted (p*(1-q)+q) T U := by
  let g (W : Finset V) : ℝ := if W ∪ T = U then 1 else 0
  let f (A : Finset V) := ∑ C : Finset V, if A ∪ C = U then ber q C else 0
  calc
    _ = ∑ A, ber p A * (if T ⊆ A then f A else 0) := by
      refine sum_congr rfl fun A _ => ?_
      by_cases h : T ⊆ A <;> simp [f,h]
    _ = p^T.card * ∑ A, ber p A * ∑ C, ber q C * g (A ∪ C) := by
      rw [force hp T f]
      congr 1
      refine sum_congr rfl fun A _ => congrArg (ber p A * ·) ?_
      unfold f
      refine sum_congr rfl fun C _ => ?_
      rw [union_right_comm]
      simp [g,mul_ite]
    _ = _ := by rw [union_test hp]; simp [g,shifted,mul_ite]

end Frag
