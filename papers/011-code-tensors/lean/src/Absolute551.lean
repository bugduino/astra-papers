import Stage551
import RawMeaning

/-! The right endomorphism is the tensor product of its one-row entries.
This statement has no projection, normalization, or auxiliary set of rows. -/
noncomputable section
namespace Candidate
open Finset
open scoped Classical ComplexConjugate

def HalfCode.matrixProduct {R Q : Type} [Fintype R] [DecidableEq R] [Fintype Q] [DecidableEq Q]
    {r : ℕ} (C : HalfCode R Q r) (I : Finset R) (D : I → Q → Q → ℂ)
    (x : ArrayOn R Q) (p : (I → Q) × (I → Q)) : ℂ :=
  ∑ a : I → Q, (∏ i, D i (a i) (p.1 i)) *
    ∑ y : ↥Iᶜ → Q, conj (codeArray C (mergeRows I p.2 y)) * x (mergeRows I a y)

def Absolute551 : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ c : ℝ, 0 < c ∧ ∃ h₀ : ℕ,
    ∀ h : ℕ, h₀ ≤ h →
    let r := Nat.sqrt h
    let q := 2 ^ (2*h)
    let R := Fin (2*r)
    let Q := Fin q
    ∀ [G : AddCommGroup Q] (C : HalfCode R Q r)
      (I : Finset R), I.card ≤ r → ClosedUnder G C →
       ((r-I.card : ℕ) : ℝ) ≤ c*(2*r) →
       ∀ (D : I → Q → Q → ℂ),
       ∀ x ∈ closure {y : ArrayOn R Q |
          Arithmetic ⌊(q : ℝ)^A⌋₊ ⌊(q : ℝ)^(c*(2*r))⌋₊ y},
        let Z := C.matrixProduct I D x
        (∑ a, ‖Z (a,a)‖) ≤ (q : ℝ)^(-c*(2*r)) * (q : ℝ)^((I.card : ℝ)/2) *
          Real.sqrt (mass Z)

theorem absolute_from535 (prior : Goal535) : Absolute551 := by
  intro A hA
  obtain ⟨c,hc,h₀,H⟩ := raw_from535 prior A hA
  refine ⟨c,hc,h₀,?_⟩
  intro h hh r q R Q G C I hi hadd ht D x hx
  obtain ⟨T,dis,sz⟩ := C.extra_exists I hi
  have E := @H h hh G C I T dis sz hadd ht D _ (unpair_cost I _ _ hx)
  have M : onColumns D ((C.cut dis sz).raw (x ∘ (pairLabels I).symm)) =
      C.matrixProduct I D x := by
    funext p
    simp only [onColumns,HalfCode.matrixProduct,HalfCode.adjoint_raw I C dis sz]
  dsimp only at E
  rw [M] at E
  exact E

end Candidate
