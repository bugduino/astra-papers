import Error536
import BoxTargets
noncomputable section
namespace Candidate
open Finset
open scoped Classical

/-- Uniform quantitative lower bound for lists lying in a product space.
Only membership of proposed derivative arrays in the stated closure
must be checked separately when this is applied to rational functions. -/
def Goal536Array : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ c : ℝ, 0 < c ∧ ∃ t₀ h₀ : ℕ, 1 ≤ t₀ ∧
    ∀ h : ℕ, h₀ ≤ h →
    let r := Nat.sqrt h
    let q := 2 ^ (2*h)
    ∀ (C : HalfCode (Fin (2*r)) (Fin q) r) (t : ℕ) (I : Finset (Fin (2*r))),
       t₀ ≤ t → I.card + t = r →
       ∀ (W : Type) [Fintype W] (B : I → Type) [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)],
       ∀ u : ∀ i, B i → Fin q → ℂ, (∀ i, Ortho (u i)) →
       ∀ v : W → I → Fin q → ℂ, (∀ w i, ∃ d, v w i = mix (u i) d) →
       ∀ x : W → ArrayOn ↥Iᶜ (Fin q),
       (∀ i, x i ∈ closure (individual ↥Iᶜ (Fin q) ⌊(q : ℝ)^A⌋₊)) →
       Fintype.card W ≤ ⌊(q : ℝ)^(c*t)⌋₊ →
       ∀ l : W → ℂ,
       (1-(∏ i, (Fintype.card (B i) : ℝ))*(q:ℝ)^(-c*t)) * (q:ℝ)^t *
          mass (mix (fun w => pure (v w)) l) ≤
          mass (mix (fun w => C.contract I (pure (v w)) - x w) l)

theorem errors_of_535 (prior : Goal535) : Goal536Array := by
  intro A hA
  obtain ⟨c,hc,t₀,h₀,one,H⟩ := prior A hA
  refine ⟨c,hc,t₀,h₀,one,?_⟩
  intro h hh r q C t I ht hi W fi B fb db u hu v hv x hx sz l
  have E : Reads C I ⌊(q:ℝ)^A⌋₊ ⌊(q:ℝ)^(c*t)⌋₊ ((q:ℝ)^(-c*t)) :=
    H h hh C t I ht hi
  have L := E.errors hi (by positivity) u hu v hv x hx sz l
  rw [Fintype.card_fin] at L
  exact L

theorem errors_of_box (prior : Box.ExactMoving) : Goal536Array :=
  errors_of_535 (goal535_of_signed prior.signed)
end Candidate
