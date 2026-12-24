import RawTrace

noncomputable section
namespace Candidate
open Finset
open scoped Classical

/-- Equation (2), including the optional tensor product on the right.
The matrix is stored with its column index first. -/
def Raw551 : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ c : ℝ, 0 < c ∧ ∃ h₀ : ℕ,
    ∀ h : ℕ, h₀ ≤ h →
    let r := Nat.sqrt h
    let q := 2 ^ (2*h)
    let R := Fin (2*r)
    let Q := Fin q
    ∀ [G : AddCommGroup Q] (C : HalfCode R Q r)
      (I T : Finset R) (dis : Disjoint I T) (sz : I.card + T.card = r),
       ClosedUnder G C →
       ((r-I.card : ℕ) : ℝ) ≤ c*(2*r) →
       ∀ (D : I → Q → Q → ℂ),
       ∀ x ∈ closure (sums ↥I ↥Iᶜ Q ⌊(q : ℝ)^A⌋₊ ⌊(q : ℝ)^(c*(2*r))⌋₊),
        let Z := onColumns D ((C.cut dis sz).raw x)
        (∑ a, ‖Z (a,a)‖) ≤ (q : ℝ)^(-c*(2*r)) * (q : ℝ)^((I.card : ℝ)/2) *
          Real.sqrt (mass Z)

theorem raw_from_diagonal (prior : Goal551Diagonal) : Raw551 := by
  intro A hA
  obtain ⟨c,hc,h₀,H⟩ := prior A hA
  refine ⟨c,hc,h₀,?_⟩
  intro h hh r q R Q G C I T dis sz hadd ht D x hx
  have E := @H h hh G C I T dis sz hadd ht D x hx
  have F := diag_rescale (Fintype.card (T → Q) : ℂ) _ E
  rw [← Cut.raw_scale] at F
  have hq : 0 < (q : ℝ) := by unfold q; positivity
  have B := diag_unsquare (c := c) hq I.card (2*r) (onColumns D ((C.cut dis sz).raw x))
  rw [Nat.cast_mul,Nat.cast_ofNat] at B
  exact B F

theorem raw_from535 (prior : Goal535) : Raw551 :=
  raw_from_diagonal (diagonal_from535 prior)

end Candidate
