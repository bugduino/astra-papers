import Together
noncomputable section
namespace Candidate
open Finset Filter
open scoped Classical

/-- The absolute per-cut result on arbitrary full codes, including nonlinear
ones, at all even lengths in the moving range. Both orientations have a budget.
Here mass is the *squared* norm. -/
def AbsoluteCuts : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ β : ℝ, 0 < β ∧ β ≤ 1 ∧ ∃ t₀ h₀ : ℕ,
    ∀ h : ℕ, h₀ ≤ h → ∀ t : ℕ, t₀ ≤ t → t ≤ Nat.sqrt h →
    let q := 2 ^ (2*h)
    ∀ (L : Type) [Fintype L] [DecidableEq L], Fintype.card L = 2*t →
    ∀ x : ArrayOn L (Fin q),
      x ∈ closure (Joined ⌊(q : ℝ)^A⌋₊ ⌊(q : ℝ)^(β*(2*t))⌋₊ (PerCut (allowance q β))) →
      ∀ C : HalfCode L (Fin q) t, (overlap (codeArray C) x)^2 ≤
        (q : ℝ)^(-β / width t) * mass (codeArray C) * mass x

theorem absoluteCuts_of_signed (prior : SignedPerSplit) : AbsoluteCuts := by
  intro A hA
  obtain ⟨β,pos,small,t₀,h₀,H⟩ := prior A hA
  refine ⟨β,pos,small,t₀,max h₀ 1,?_⟩
  intro h hh t ht he q L fi de sz x hx C
  have E : overlap (codeArray C) x = ∑ y ∈ C.words, ‖x y‖ := by
    simp [overlap,codeArray,apply_ite,← sum_filter]
  rw [E,C.indicator_mass,Fintype.card_fin]
  have K := H h (by omega) t ht he L sz x hx
  have N : 0 ≤ (q : ℝ)^(-β / width t) * (q : ℝ)^t * mass x :=
    mul_nonneg (by positivity) (mass_nn _)
  apply signed_to_partial (h := h) (by omega) he sz x N K
  intro S hs i j heq
  exact (C.half S hs).1 (funext fun a => heq a.val a.property)

/-- The route used in the manuscript starts at two *signed* comparisons.
The optional stronger box certificates are not assumed here. -/
theorem signed_consequences (x : SignedMoving) (y : SignedPerSplit) :
    AbsoluteCuts ∧ Goal532Uniform ∧ Goal532 ∧ Goal535 ∧ Goal536Array ∧ Goal539 ∧
    Goal540Poly ∧ Goal540Common ∧ Absolute551 ∧ Goal551 ∧ Goal552 := by
  have a := goal535_of_signed x
  have b := goal539_of_splits y
  exact ⟨absoluteCuts_of_signed y, goal532Uniform_of_splits y, goal532_of_splits y, a,
    errors_of_535 a, b, goal540Poly_of_splits y, common_of_539 b,
    diagonal_of_signed x, goal551_of_signed x, goal552_of_signed x⟩
end Candidate
