import AdaptiveChain
import SixEach

/-! Restricted cuts and the six-fold trace recurrence. The law comes first. The plan is selected
without the complementary factors or test array, and works for all of
them at once. The sample space includes zero-probability histories. -/
noncomputable section
namespace Candidate.HalfCode
open Finset Mask
open scoped ComplexConjugate Classical
variable {R A Q : Type} [Fintype R] [DecidableEq R] [Fintype Q] [DecidableEq Q] [Nonempty Q]
variable {I L : Finset R} {n r t : ℕ}

theorem adaptive_six (C : HalfCode R Q r) (ht : 1 ≤ t) (hi : I.card+t=r)
    (hj : 0 < I.card) (N : R → ℝ)
    (lower : ∀ i ∈ I, 1 ≤ N i) (upper : ∀ i ∈ I, N i ≤ Fintype.card Q) :
    ∃ p : Law, (∏ i ∈ I, p.θ * N i) = 1 ∧
    ∀ (b : ℕ) (sets : Fin b → Fin I.card → Prop), (∀ i, ∃ k, sets i k) →
    ∀ (F : Fin b → labels Q I.card → ℂ), (∀ i, localOn (sets i) (F i)) →
    ∃ v : Plan Q I.card, Allowed p b v ∧
      (∀ ω i (g : labels Q I.card → ℂ),
        localOn (fun k => ¬sets i k) g → consume (v ω) (fun a => F i a * g a) = 0) ∧
      ∀ (u : R → Q → ℂ), (∀ i ∈ I, mass (u i) = 1) →
      (∀ i ∈ I, ∀ b, ‖u i b‖^2 * N i ≤ 4) →
      ∀ (z : ↥C.words → ℂ), (∀ w, ‖z w‖ =
        (Real.sqrt ((Fintype.card Q : ℝ)^t))⁻¹ * block u I w.val) →
      ∀ {L : Finset R} {J : Fin I.card ↪ R}, Remaining I L J r →
      ∀ {A : Type} [Fintype A] (e : A ≃ (L → Q)) (X : Input Q A I.card),
        let U := C.target e z J
        mass (branch p v X) ≤ mass (bare X) ∧
        ‖cross (bare U) (bare X) - cross (branch p (plain p) U) (branch p v X)‖^2 ≤
          I.card * Real.sqrt (b * (6^(I.card-1) / (Fintype.card Q : ℝ))) *
            (mass (bare X) - mass (branch p v X)) := by
  obtain ⟨p,_,hn⟩ := density_law I hj N lower upper
  refine ⟨p,hn,?_⟩
  intro b sets active F hf
  obtain ⟨v,hv,kill⟩ := remove_products p (Classical.arbitrary Q) sets active F hf
  refine ⟨v,hv,kill,?_⟩
  intro u unit cap z hz L J s A _ e X U
  have hw (i) (h : i ∈ I) := zero_le_one.trans (lower i h)
  have cost := C.six_budgets p ht hi N hw hn.ge u unit cap z hz b le_rfl s e
  exact adapted (Real.sqrt_nonneg _) hv U X cost

end Candidate.HalfCode
