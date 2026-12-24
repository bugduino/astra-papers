import Common540
import BoxTargets
noncomputable section
namespace Candidate
open Finset
open scoped Classical

def Goal540Common : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ c : ℝ, 0 < c ∧ ∃ t₀ h₀ : ℕ, 2 ≤ t₀ ∧
    ∀ h : ℕ, h₀ ≤ h →
    let r := Nat.sqrt h
    let q := 2 ^ (2*h)
    ∀ (C : HalfCode (Fin (2*r)) (Fin q) r) (t : ℕ) (I : Finset (Fin (2*r))),
       t₀ ≤ t → I.card + t = r →
       let ε := (q : ℝ)^((-2*c) / Real.sqrt (Real.log (2*t)))
       ∀ (V : Type) [Fintype V] (B : I → Type) [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)],
       ∀ u : ∀ i, B i → Fin q → ℂ, (∀ i, Ortho (u i)) →
       ∀ x : V → ArrayOn ↥Iᶜ (Fin q),
       (∀ i, x i ∈ closure (individual ↥Iᶜ (Fin q) ⌊(q : ℝ)^A⌋₊)) →
       Fintype.card V ≤ ⌊(q : ℝ)^(c*t)⌋₊ →
       ∀ (cap : Finset ↥Iᶜ → ℕ) (b : ∀ S : Finset ↥Iᶜ, Fin (cap S) → ArrayOn ↥S (Fin q)),
       (∑ S ∈ univ.filter Proper, cap S) ≤ ⌊(q:ℝ)^c⌋₊ →
       let P := ∏ i, (Fintype.card (B i) : ℝ)
       P*ε < 1 →
       ∃ L : ArrayOn ↥Iᶜ (Fin q) →ₗ[ℂ] ArrayOn ↥I (Fin q),
          (∀ v ∈ generated (frame u), ∀ z ∈ generated x ⊔ blockSpan cap b,
            L (C.contract I v + z) = v) ∧
          ∀ y, (1-P*ε) * (q:ℝ)^t * mass (L y) ≤ mass y

theorem common_of_539 (prior : Goal539) : Goal540Common := by
  intro A hA
  obtain ⟨c,hc,t₀,h₀,one,H⟩ := prior A hA
  refine ⟨c,hc,t₀,h₀,one,?_⟩
  intro h hh r q C t I ht hi ε V fi B fb db u hu x hx sz cap b tot P l
  have K : 0 < (1-P*ε)*(Fintype.card (Fin q) : ℝ)^t := by
    rw [Fintype.card_fin]
    have := sub_pos.mpr l
    unfold q
    positivity
  have E := (H h hh C t I ht hi).common hi (by positivity) u hu x hx sz cap b tot K
  rw [Fintype.card_fin] at E
  exact E

theorem common_of_box (prior : Box.ExactPerSplit) : Goal540Common :=
  common_of_539 (goal539_of_splits prior.signed)
end Candidate
