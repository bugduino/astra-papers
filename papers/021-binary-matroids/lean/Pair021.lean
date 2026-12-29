import Core021
noncomputable section
namespace StrictRank
open Finset Matrix
open scoped Classical Matrix

variable {X Z : Type} [Fintype Z] [DecidableEq Z]

theorem fiber_sq (A : Finset X) (p : X → Z) (u : X → ℝ)
    (hu : ∀ i, |u i| ≤ 1) (a : ℝ)
    (hn : ∀ z, ((A.filter fun x => p x = z).card : ℝ) ≤ a) :
    (∑ z, (∑ i ∈ A.filter (fun x => p x = z), u i)^2) ≤ a * A.card := by
  let D z := A.filter (fun x => p x = z)
  have he (z : Z) : |∑ i ∈ D z, u i| ≤ (D z).card :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => hu i)).trans (by simp))
  have ee : ∑ z, ((D z).card : ℝ) = A.card := by
    simpa [D] using sum_fiberwise A p (fun _ => (1:ℝ))
  rw [← ee, mul_sum]
  apply sum_le_sum
  intro z _
  rw [← sq_abs, sq]
  exact mul_le_mul ((he z).trans (hn z)) (he z) (abs_nonneg _)
    ((Nat.cast_nonneg _).trans (hn z))

theorem pair_square (H : Matrix Z Z ℝ)
    (hH : ∀ j k, (∑ i, H i j * H i k) = if j=k then (Fintype.card Z : ℝ) else 0)
    (a b : Z → ℝ) :
    (∑ i, ∑ j, a i * b j * H i j)^2 ≤
      (∑ i, a i ^ 2) * ((Fintype.card Z : ℝ) * ∑ j, b j ^ 2) := by
  let g i := ∑ j, b j * H i j
  have eg : ∑ i, (g i)^2 = (Fintype.card Z : ℝ) * ∑ j, b j^2 := by
    calc
      _ = ∑ i, ∑ j, ∑ k, (b j * b k) * (H i j * H i k) := by
        simp only [g,sq,sum_mul_sum]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
          sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
      _ = ∑ j, ∑ k, b j * b k * (∑ i, H i j * H i k) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro j _
        rw [sum_comm]
        simp only [mul_sum]
      _ = _ := by simp [hH,mul_ite,← sum_mul,sq,mul_comm]
  rw [← eg]
  simpa only [g,mul_sum,← mul_assoc] using sum_mul_sq_le_sq_mul_sq univ a g


theorem pair_project (H : Matrix Z Z ℝ)
    (hH : ∀ j k, (∑ i, H i j * H i k) = if j=k then (Fintype.card Z : ℝ) else 0)
    (A B : Finset X) (p : X → Z) (u v : X → ℝ)
    (hu : ∀ i, |u i| ≤ 1) (hv : ∀ i, |v i| ≤ 1)
    (a b : ℝ) (ha : 0 ≤ a)
    (hA : ∀ z, ((A.filter fun x => p x = z).card : ℝ) ≤ a)
    (hB : ∀ z, ((B.filter fun x => p x = z).card : ℝ) ≤ b) :
    (∑ i ∈ A, ∑ j ∈ B, u i * v j * H (p i) (p j))^2 ≤
      (a * A.card) * ((Fintype.card Z : ℝ) * (b * B.card)) := by
  let U z := ∑ i ∈ A.filter (fun x => p x = z), u i
  let V z := ∑ j ∈ B.filter (fun x => p x = z), v j
  have eq : (∑ i ∈ A, ∑ j ∈ B, u i * v j * H (p i) (p j)) =
      ∑ i, ∑ j, U i * V j * H i j := by
    rw [← sum_fiberwise A p]
    apply sum_congr rfl
    intro i _
    simp only [U,V,sum_mul_sum,sum_mul]
    rw [sum_comm (s:=univ)]
    apply sum_congr rfl
    intro x hx
    rw [← sum_fiberwise B p]
    simp only [mul_sum,sum_mul]
    exact sum_congr rfl fun j _ => sum_congr rfl fun y hy =>
      by rw [(mem_filter.mp hx).2,(mem_filter.mp hy).2]
  rw [eq]
  refine (pair_square H hH U V).trans ?_
  exact mul_le_mul (fiber_sq A p u hu a hA)
    (mul_le_mul_of_nonneg_left (fiber_sq B p v hv b hB) (by positivity))
    (by positivity) (by positivity)
end StrictRank
