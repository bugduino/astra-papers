import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval

/-!
Independent draws of low-dimensional subspaces. Select a quotient once
for the whole distribution. In it the average dimension of an
intersection with a fixed subspace drops by a factor at least two.
-/
namespace BlockIntersection
open Module Submodule Finset
noncomputable section
open Classical

variable {F M I : Type} [Field F] [AddCommGroup M] [Module F M]
  [FiniteDimensional F M] [Fintype I]

def dim (X : Submodule F M) : ℤ := finrank F X

def score (V : I → Submodule F M) (X : Submodule F M) : ℤ :=
  2 * ∑ i, dim (V i ⊓ X) - (Fintype.card I : ℤ) * dim X

lemma score_le (V : I → Submodule F M) (X : Submodule F M) (k : ℕ)
    (hV : ∀ i, finrank F (V i) ≤ k) :
    score V X ≤ 2 * (Fintype.card I : ℤ) * k := by
  have hh : ∑ i, dim (V i ⊓ X) ≤ ∑ _i : I, (k : ℤ) := by
    apply Finset.sum_le_sum
    intro i _
    exact Int.ofNat_le.mpr ((Submodule.finrank_mono inf_le_left).trans (hV i))
  simp only [Finset.sum_const, nsmul_eq_mul, card_univ] at hh
  have ht : 0 ≤ (Fintype.card I : ℤ) * dim X :=
    mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  unfold score
  linarith

lemma choose_space [Nonempty I] (V : I → Submodule F M) (k : ℕ)
    (hV : ∀ i, finrank F (V i) ≤ k) :
    ∃ U : Submodule F M, finrank F U ≤ 2*k ∧ ∀ X, score V X ≤ score V U := by
  let S := (Set.range (score V)) ∩ Set.Icc 0 (2*(Fintype.card I : ℤ)*k)
  have hz : score V ⊥ = 0 := by
    unfold score
    simp_rw [inf_bot_eq]
    simp [dim]
  have hs : S.Nonempty := by
    refine ⟨score V ⊥, ⟨⊥,rfl⟩, hz.ge, score_le V ⊥ k hV⟩
  have hf : S.Finite := (Set.finite_Icc _ _).subset Set.inter_subset_right
  obtain ⟨z, ⟨⟨U, rfl⟩, hi⟩, hzmax⟩ := hf.exists_maximal_wrt id S hs
  have hu : 0 ≤ score V U := hi.1
  refine ⟨U, ?_, ?_⟩
  · have hh : ∑ i, dim (V i ⊓ U) ≤ ∑ _i : I, (k : ℤ) := by
      apply Finset.sum_le_sum
      intro i _
      exact Int.ofNat_le.mpr ((Submodule.finrank_mono inf_le_left).trans (hV i))
    simp only [Finset.sum_const, nsmul_eq_mul, card_univ] at hh
    have hc : (0 : ℤ) < Fintype.card I := Int.ofNat_lt.mpr Fintype.card_pos
    have h' : (Fintype.card I : ℤ) * dim U ≤ (Fintype.card I : ℤ) * (2*k) := by
      unfold score at hu
      linarith
    have hl := le_of_mul_le_mul_left h' hc
    unfold dim at hl
    omega
  · intro X
    by_cases h : score V X ≤ score V U
    · exact h
    · have h' := (lt_of_not_ge h).le
      have he : score V U = score V X := hzmax (score V X)
        ⟨⟨X,rfl⟩, hu.trans h', score_le V X k hV⟩ h'
      exact he.ge

lemma relative (V U W : Submodule F M) (h : U ≤ W) :
    dim ((V ⊔ U) ⊓ W) - dim U = dim (V ⊓ W) - dim (V ⊓ U) := by
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq V U
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq V W
  have h₃ := Submodule.finrank_sup_add_finrank_inf_eq (V ⊔ U) W
  rw [sup_assoc,sup_eq_right.mpr h] at h₃
  unfold dim
  omega

lemma contraction {V : I → Submodule F M} {U W : Submodule F M}
    (hu : ∀ X, score V X ≤ score V U) (hw : U ≤ W) :
    2 * ∑ i, (dim ((V i ⊔ U) ⊓ W) - dim U)
      ≤ (Fintype.card I : ℤ) * (dim W - dim U) := by
  simp_rw [relative _ _ _ hw]
  rw [sum_sub_distrib]
  have h := hu W
  unfold score at h
  linarith


/-- Number of ordered tuples on which the common intersection
    in the quotient by U is nonzero. The initial W must contain U. -/
def bad (V : I → Submodule F M) (U : Submodule F M) :
    ℕ → Submodule F M → ℤ
  | 0, W => if U < W then 1 else 0
  | d+1, W => ∑ i, bad V U d ((V i ⊔ U) ⊓ W)

theorem sample_bound {V : I → Submodule F M} {U : Submodule F M}
    (hu : ∀ X, score V X ≤ score V U) (d : ℕ)
    (W : Submodule F M) (hw : U ≤ W) :
    2^d * bad V U d W ≤ (Fintype.card I : ℤ)^d * (dim W - dim U) := by
  induction d generalizing W with
  | zero =>
    simp only [bad,pow_zero,one_mul]
    unfold dim
    split
    · rename_i h
      have hh := Submodule.finrank_lt_finrank_of_lt h
      omega
    · have hh := Submodule.finrank_mono hw
      omega
  | succ d ih =>
    let n : ℤ := Fintype.card I
    have hc : 0 ≤ n^d := pow_nonneg (Int.natCast_nonneg _) d
    have hi : 2^d * (∑ i, bad V U d ((V i ⊔ U) ⊓ W)) ≤
        n^d * ∑ i, (dim ((V i ⊔ U) ⊓ W) - dim U) := by
      rw [mul_sum, mul_sum]
      apply sum_le_sum
      intro i _
      exact ih _ (le_inf le_sup_right hw)
    have hs := mul_le_mul_of_nonneg_left (contraction hu hw) hc
    rw [bad, pow_succ, pow_succ]
    change 2^d * 2 * _ ≤ n^d * n * _
    change n^d * _ ≤ n^d * (n * _) at hs
    linarith

theorem independent_intersection [Nonempty I] (V : I → Submodule F M) (k : ℕ)
    (hV : ∀ i, finrank F (V i) ≤ k) :
    ∃ U : Submodule F M, finrank F U ≤ 2*k ∧
      ∀ d, 2^d * bad V U d ⊤ ≤ (Fintype.card I : ℤ)^d * (finrank F M : ℤ) := by
  obtain ⟨U,hu,h⟩ := choose_space V k hV
  refine ⟨U, hu, fun d => (sample_bound h d ⊤ le_top).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Int.natCast_nonneg _) d)
  have he := Submodule.finrank_le (⊤ : Submodule F M)
  unfold dim
  omega

#print axioms independent_intersection
end
end BlockIntersection
