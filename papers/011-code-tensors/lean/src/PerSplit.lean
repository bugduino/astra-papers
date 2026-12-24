import Budget
import FromMixed
import FieldUniform
noncomputable section
namespace Candidate
open Finset Filter
open scoped Classical

def allowance {R : Type} [Fintype R] [DecidableEq R] (q : ℕ) (β : ℝ) (S : Finset R) :=
  ⌊(q : ℝ) ^ (β * Real.sqrt (min S.card Sᶜ.card : ℕ))⌋₊

def SignedPerSplit : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ β : ℝ, 0 < β ∧ β ≤ 1 ∧ ∃ t₀ h₀ : ℕ,
    ∀ h : ℕ, h₀ ≤ h → ∀ t : ℕ, t₀ ≤ t → t ≤ Nat.sqrt h →
    let q := 2 ^ (2*h)
    ∀ (L : Type) [Fintype L] [DecidableEq L], Fintype.card L = 2*t →
    ∀ x : ArrayOn L (Fin q),
      x ∈ closure (Joined ⌊(q : ℝ)^A⌋₊ ⌊(q : ℝ)^(β*(2*t))⌋₊ (PerCut (allowance q β))) →
      ∀ᶠ n : ℕ in atTop, SignedCap t (tensorEntries x n)
        (((q : ℝ)^(-β / width t) * (q : ℝ)^t * mass x)^n)

theorem mixed_of_splits (prior : SignedPerSplit) : SignedMixedMoving := by
  intro A hA
  obtain ⟨β,hβ,b,t₀,h₀,H⟩ := prior A hA
  refine ⟨β,hβ,b,t₀,h₀,?_⟩
  intro h hh t ht he q L fi de sz x hx
  apply H h hh t ht he L sz x
  have one : (1:ℝ) ≤ q := by unfold q; exact_mod_cast one_le_pow₀ (n := 2*h) (by decide : (1:ℕ) ≤ 2)
  have big := enlarge_joined (le_refl _) (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le one
    (show β*t ≤ β*(2*t) by nlinarith [Nat.cast_nonneg (α := ℝ) t]))) (le_refl _) hx
  apply closure_mono _ big
  rintro z ⟨a,y,ha,hy,eq⟩
  refine ⟨a,y,ha,hy.per_split ?_,eq⟩
  intro S hs
  have hc : Sᶜ.Nonempty := by
    by_contra hn
    exact hs.2 ((compl_eq_empty_iff _).mp (not_nonempty_iff_eq_empty.mp hn))
  have hp : (1:ℝ) ≤ (min S.card Sᶜ.card : ℕ) :=
    by exact_mod_cast le_min (card_pos.mpr hs.1) (card_pos.mpr hc)
  have ho : (1:ℝ) ≤ q := by unfold q; exact_mod_cast one_le_pow₀ (n := 2*h) (by decide : (1:ℕ) ≤ 2)
  apply Nat.floor_mono
  apply Real.rpow_le_rpow_of_exponent_le ho
  exact le_mul_of_one_le_right hβ.le (Real.one_le_sqrt.mpr hp)

theorem goal539_of_splits (prior : SignedPerSplit) : Goal539 :=
  goal539_of_signed (mixed_of_splits prior)
theorem goal540Poly_of_splits (prior : SignedPerSplit) : Goal540Poly :=
  goal540Poly_of_signed (mixed_of_splits prior)

end Candidate
