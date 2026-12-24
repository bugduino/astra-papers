import BlockSpan
import Simultaneous
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {R A V : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]
  [Fintype V] {r t s K D : ℕ} {I : Finset R} {ε : ℝ}
  {B : I → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  {C : HalfCode R A r}

theorem ProjectedComparison.common (H : ProjectedComparison C I s K D ε)
    (ht : I.card+t=r) (he : 0 ≤ ε) (u : ∀ i, B i → A → ℂ) (hu : ∀ i, Ortho (u i))
    (x : V → ArrayOn ↥Iᶜ A) (hx : ∀ i, x i ∈ closure (individual ↥Iᶜ A s))
    (size : Fintype.card V ≤ K) (cap : Finset ↥Iᶜ → ℕ)
    (b : ∀ S : Finset ↥Iᶜ, Fin (cap S) → ArrayOn ↥S A)
    (total : ∑ S ∈ univ.filter Proper, cap S ≤ D)
    (hk : 0 < (1-(∏ i, (Fintype.card (B i) : ℝ))*ε) * (Fintype.card A : ℝ)^t) :
    ∃ L : ArrayOn ↥Iᶜ A →ₗ[ℂ] ArrayOn ↥I A,
        (∀ v ∈ generated (frame u), ∀ z ∈ generated x ⊔ blockSpan cap b,
          L (C.contract I v + z) = v) ∧
        ∀ y, (1-(∏ i, (Fintype.card (B i) : ℝ))*ε) * (Fintype.card A : ℝ)^t *
            mass (L y) ≤ mass y := by
  have E : 0 < (1-(Fintype.card (∀ i, B i) : ℝ)*ε) * (Fintype.card A : ℝ)^t := by
    simpa only [Fintype.card_pi,Nat.cast_prod] using hk
  obtain ⟨L,good,small⟩ := H.recover ht he (fun (v : ∀ i, B i) i => u i (v i))
      (frame_ortho hu) (generated x ⊔ blockSpan cap b)
      (fun _ hz => joint_span x hx size cap b total hz) E
  simp only [Fintype.card_pi,Nat.cast_prod] at small
  exact ⟨L,good,small⟩

omit [Fintype R] [DecidableEq A] [Fintype A] [∀ i, DecidableEq (B i)] in
theorem in_frame (u : ∀ i, B i → A → ℂ) (v : I → A → ℂ)
    (hv : ∀ i, ∃ d, v i = mix (u i) d) (a : ℂ) :
    a • pure v ∈ generated (frame u) := by
  choose d hd using hv
  apply Submodule.smul_mem
  exact ⟨_,(congrArg pure (funext hd)).trans (frame_expand u d)⟩

end Candidate
