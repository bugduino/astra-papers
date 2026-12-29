import Core021
import Mathlib.Data.Finset.SymmDiff

noncomputable section
namespace StrictRank
open Finset Matrix
open scoped Classical Matrix symmDiff

variable {α I : Type} [Fintype α] [DecidableEq I]

theorem rankScale (c : ℝ) (M : Matrix α α ℝ) : (c • M).rank ≤ M.rank := by
  have eq : c • M = mask M (prodM (fun _ => c) (fun _ => 1)) := by
    ext x y
    change c * M x y = M x y * (c * 1)
    ring
  rw [eq]
  exact scaledRank _ _ _

theorem rankDiff (A B : Matrix α α ℝ) : (A-B).rank ≤ A.rank+B.rank := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ B]
  exact (rank_add _ _).trans (Nat.add_le_add_left (rankScale _ _) _)

theorem rankTotal {J : Type} {s : Finset J} {M : J → Matrix α α ℝ} {K : ℕ}
    (h : ∀ i ∈ s, (M i).rank ≤ K) : (∑ i ∈ s, M i).rank ≤ s.card * K := by
  exact (rank_sum s M).trans ((sum_le_sum h).trans (by simp))

def trunc (R : Matrix α α ℝ) (C : Finset I → Matrix α α ℝ)
    (P : Finset (Finset I)) := ∑ T ∈ P, mask R (C T)
def deficit (C : Finset I → Matrix α α ℝ) (W : Finset I) : Matrix α α ℝ :=
  Matrix.of fun x y => 1 - C W x y

def Boundary (R : Matrix α α ℝ) (C : Finset I → Matrix α α ℝ)
    (P : Finset (Finset I)) (B : ℕ) (W : Finset I) : Prop :=
  ∀ T ∈ P, T ∆ W ∉ P → (mask R (C T)).rank ≤ B ∧ (mask R (C (T ∆ W))).rank ≤ B

theorem toggle (R : Matrix α α ℝ) (C : Finset I → Matrix α α ℝ)
    (mul : ∀ S T x y, C (S ∆ T) x y = C S x y * C T x y)
    (P : Finset (Finset I)) (W : Finset I) (B : ℕ) (h : Boundary R C P B W) :
    (mask (trunc R C P) (deficit C W)).rank ≤ P.card * (B+B) := by
  let F (T : Finset I) := mask R (C T)
  let A := P.filter (fun T => T ∆ W ∈ P)
  let D := P.filter (fun T => T ∆ W ∉ P)
  have he : mask (trunc R C P) (deficit C W) = ∑ T ∈ P, (F T - F (T ∆ W)) := by
    ext x y
    change (∑ T ∈ P, mask R (C T)) x y * (1 - C W x y) = _
    rw [Matrix.sum_apply,sum_mul,Matrix.sum_apply]
    apply sum_congr rfl
    intro T _
    change R x y * C T x y * (1 - C W x y) =
      R x y * C T x y - R x y * C (T ∆ W) x y
    rw [mul]
    ring
  have ha (T : Finset I) (ht : T ∈ A) : T ∆ W ∈ A := by
    obtain ⟨hp,hq⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨hq, by simpa only [symmDiff_symmDiff_cancel_right] using hp⟩
  have eq : (∑ T ∈ A, F T) = ∑ T ∈ A, F (T ∆ W) := by
    exact sum_bij' (fun T _ => T ∆ W) (fun T _ => T ∆ W) ha ha
      (fun _ _ => symmDiff_symmDiff_cancel_right _ _)
      (fun _ _ => symmDiff_symmDiff_cancel_right _ _) (fun _ _ => by simp)
  have hd : (∑ T ∈ P, (F T - F (T ∆ W))) = ∑ T ∈ D, (F T - F (T ∆ W)) := by
    rw [← sum_filter_add_sum_filter_not P (fun T => T ∆ W ∈ P)]
    change (∑ T ∈ A, (F T - F (T ∆ W))) + _ = _
    rw [sum_sub_distrib,eq,sub_self,zero_add]
  rw [he,hd]
  apply le_trans _ (Nat.mul_le_mul_right _ (show D.card ≤ P.card from card_filter_le _ _))
  apply rankTotal
  intro T ht
  obtain ⟨l,r⟩ := h T (mem_filter.mp ht).1 (mem_filter.mp ht).2
  exact (rankDiff _ _).trans (Nat.add_le_add l r)


/-- Averaging over the locally determined tests removes all inconsistent pairs at once. -/
def discard (C : Finset I → Matrix α α ℝ)
    (G : Finset (Finset I)) : Matrix α α ℝ :=
  (G.card : ℝ)⁻¹ • ∑ W ∈ G, deficit C W

theorem discardRank (R : Matrix α α ℝ) (C : Finset I → Matrix α α ℝ)
    (mul : ∀ S T x y, C (S ∆ T) x y = C S x y * C T x y)
    (P G : Finset (Finset I)) (B : ℕ) (h : ∀ W ∈ G, Boundary R C P B W) :
    (mask (trunc R C P) (discard C G)).rank ≤ G.card * (P.card * (B+B)) := by
  rw [discard,map_smul,map_sum]
  exact (rankScale _ _).trans (rankTotal fun W hw => toggle _ _ mul _ _ _ (h W hw))

omit [Fintype α] in
theorem discard_eq (C : Finset I → Matrix α α ℝ)
    (mul : ∀ S T x y, C (S ∆ T) x y = C S x y * C T x y)
    (G : Finset (Finset I)) (closed : ∀ S ∈ G, ∀ T ∈ G, S ∆ T ∈ G)
    (x y : α) : discard C G x y = if ∀ W ∈ G, C W x y = 1 then 0 else 1 := by
  simp only [discard,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,deficit,of_apply]
  split
  next h => rw [sum_eq_zero (fun W hw => sub_eq_zero.mpr (h W hw).symm),mul_zero]
  next h =>
    push_neg at h
    obtain ⟨W,hw,hn⟩ := h
    have eq : ∑ T ∈ G, C T x y = (∑ T ∈ G, C T x y) * C W x y := by
      rw [sum_mul]
      exact sum_bij' (fun T _ => T ∆ W) (fun T _ => T ∆ W)
        (fun T ht => closed T ht W hw) (fun T ht => closed T ht W hw)
        (fun _ _ => symmDiff_symmDiff_cancel_right _ _)
        (fun _ _ => symmDiff_symmDiff_cancel_right _ _)
        (fun T _ => by rw [← mul,symmDiff_symmDiff_cancel_right])
    have zero : ∑ T ∈ G, C T x y = 0 := by
      refine Classical.byContradiction fun hn' => ?_
      apply hn
      exact mul_left_cancel₀ hn' (by rw [mul_one]; exact eq.symm)
    have pos := card_pos.mpr (show G.Nonempty from ⟨W,hw⟩)
    rw [sum_sub_distrib,zero,sub_zero,sum_const,nsmul_eq_mul,mul_one]
    exact inv_mul_cancel₀ (by positivity)

def violations (C : Finset I → Matrix α α ℝ) (J : Finset I) : Matrix α α ℝ :=
  (2 : ℝ)⁻¹ • ∑ i ∈ J, deficit C {i}

theorem violationsRank (R : Matrix α α ℝ) (C : Finset I → Matrix α α ℝ)
    (mul : ∀ S T x y, C (S ∆ T) x y = C S x y * C T x y)
    (P : Finset (Finset I)) (J : Finset I) (B : ℕ)
    (h : ∀ i ∈ J, Boundary R C P B {i}) :
    (mask (trunc R C P) (violations C J)).rank ≤ J.card * (P.card * (B+B)) := by
  rw [violations,map_smul,map_sum]
  exact (rankScale _ _).trans (rankTotal fun i hi => toggle _ _ mul _ _ _ (h i hi))

end StrictRank
