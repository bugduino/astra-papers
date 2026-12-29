import Character021

noncomputable section
namespace StrictRank
open Finset Matrix
open scoped Classical Matrix
variable {E B I : Type} [Fintype E] [Fintype B]

theorem score_eq (test : I → E → Bit) (tw : I → Word E B → Bit)
    (P : Finset (Finset I)) (A D : Finset (Word E B)) :
    score (walsh E B) (trunc (walsh E B) (chars test tw) P) (prodM (ind A) (ind D)) =
    ∑ x ∈ A, ∑ y ∈ D, ∑ T ∈ P, chars test tw T x y := by
  let R := walsh E B
  let Y := trunc R (chars test tw) P
  change (∑ x, ∑ y, R x y * (Y x y * (ind A x * ind D y))) = _
  simp only [← mul_assoc, ind, mul_ite, mul_one, mul_zero, ← ite_sum_zero, ← sum_filter,
    filter_mem_eq_inter, univ_inter]
  simp only [R,Y,trunc_entry]

theorem score_lower (test : I → E → Bit) (tw : I → Word E B → Bit)
    (P : Finset (Finset I)) (A D : Finset (Word E B)) (hP : ∅ ∈ P)
    (est : ∀ T ∈ P, -(A.card * (D.card:ℝ)) ≤
      2 * P.card * ∑ x ∈ A, ∑ y ∈ D, chars test tw T x y) :
    (A.card : ℝ) * D.card ≤
      2 * score (walsh E B) (trunc (walsh E B) (chars test tw) P) (prodM (ind A) (ind D)) := by
  let F T := ∑ x ∈ A, ∑ y ∈ D, chars test tw T x y
  let a := (A.card : ℝ)*D.card
  have he : F ∅ = a := by simp [F,chars,a]
  have h (T) (ht : T ∈ P) :
      (if T = ∅ then 2 * (P.card : ℝ) * a else 0) - a ≤ 2 * P.card * F T := by
    split
    next ht => rw [ht,he]; exact sub_le_self _ (by unfold a; positivity)
    next => rw [zero_sub]; exact est _ ht
  have sum := sum_le_sum h
  rw [sum_sub_distrib,sum_ite_eq' P ∅,if_pos hP,sum_const,nsmul_eq_mul,← mul_sum] at sum
  have ppos : 0 < (P.card : ℝ) := by exact_mod_cast card_pos.mpr ⟨_,hP⟩
  rw [score_eq]
  have e : (∑ x ∈ A, ∑ y ∈ D, ∑ T ∈ P, chars test tw T x y) = ∑ T ∈ P, F T := by
    unfold F
    rw [sum_comm (s:=P)]
    exact sum_congr rfl fun x _ => sum_comm
  rw [e]
  change a ≤ _
  apply le_of_mul_le_mul_left _ ppos
  linarith

theorem pays_ind {α : Type} [Fintype α] (R Y : Matrix α α ℝ)
    (A D : Finset α) (q : ℝ) (hq : 0 ≤ q)
    (h : q ≤ score R Y (prodM (ind A) (ind D))) :
    pays R Y q (prodM (ind A) (ind D)) := by
  intro x y
  apply le_trans _ h
  apply mul_le_of_le_one_right hq
  change |ind A x * ind D y| ≤ 1
  unfold ind
  split <;> split <;> norm_num

end StrictRank
