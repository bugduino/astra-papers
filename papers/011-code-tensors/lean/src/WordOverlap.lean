import PerSplit
noncomputable section
namespace Candidate
open Finset Filter
open scoped Classical
variable {R A : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A] {r : ℕ}

theorem HalfCode.indicator_mass (C : HalfCode R A r) :
    mass (codeArray C) = (Fintype.card A : ℝ)^r := by
  have E : mass (codeArray C) = ∑ _ ∈ C.words, (1:ℝ) := by
    rw [mass,← sum_filter_of_ne (p := fun y => y ∈ C.words)]
    · simp [codeArray,apply_ite]
    · intro i _ ne
      by_contra hn
      simp [codeArray,hn] at ne
  have H := C.word_count
  rw [Fintype.card_coe] at H
  rw [E,sum_const,nsmul_eq_mul,mul_one,H,Nat.cast_pow]

theorem PartialCap.cross_code {x : ArrayOn R A} {p : ℝ}
    (h : PartialCap r x (p * (Fintype.card A : ℝ)^r * mass x)) (C : HalfCode R A r) :
    ‖cross (codeArray C) x‖^2 ≤ p * mass (codeArray C) * mass x := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (cross_le _ _) 2).trans
  have E : overlap (codeArray C) x = ∑ y ∈ C.words, ‖x y‖ := by
    simp [overlap,codeArray,apply_ite,← sum_filter]
  rw [E,C.indicator_mass]
  apply h
  intro S hs i j he
  exact (C.half S hs).1 (funext fun a => he a.val a.property)

end Candidate
