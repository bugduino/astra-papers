import MeanValue
noncomputable section
namespace Candidate.HalfCode
open Finset Mask
open scoped ComplexConjugate Classical
variable {R A Q : Type} [Fintype R] [DecidableEq R] [Fintype Q] [DecidableEq Q] [Nonempty Q]
variable {I L : Finset R} {n r t : ℕ}

theorem target_norm [Fintype A] (C : HalfCode R Q r) (hi : I.card+t=r)
    (u : R → Q → ℂ) (unit : ∀ i ∈ I, mass (u i) = 1) (z : ↥C.words → ℂ)
    (hz : ∀ w, ‖z w‖ =
      (Real.sqrt ((Fintype.card Q : ℝ)^t))⁻¹ * block u I w.val)
    {J : Fin n ↪ R} (hj : 0 < n) (s : Remaining I L J r) (e : A ≃ (L → Q)) :
    mass (bare (C.target e z J)) = 1 := by
  cases n with
  | zero => omega
  | succ n =>
    let a : ↥(∅ : Finset R) → Q := fun x => isEmptyElim x
    rw [front_mass,C.front_target e z a,C.coded_energy a _ _ z (by omega) s.front]
    exact C.weight_mass z hi u unit hz

/-- All adapted sequences with a per-history budget. The upper bound
is the square of the sharper form in the independent check of 538. -/
theorem all_plans (C : HalfCode R Q r) (ht : 1 ≤ t) (hi : I.card+t=r)
    (hj : 0 < I.card) (N : R → ℝ)
    (lower : ∀ i ∈ I, 1 ≤ N i) (upper : ∀ i ∈ I, N i ≤ Fintype.card Q) :
    ∃ p : Law, (∏ i ∈ I, p.θ * N i) = 1 ∧
      ∀ (u : R → Q → ℂ), (∀ i ∈ I, mass (u i) = 1) →
      (∀ i ∈ I, ∀ b, ‖u i b‖^2 * N i ≤ 4) →
      ∀ (z : ↥C.words → ℂ), (∀ w, ‖z w‖ =
        (Real.sqrt ((Fintype.card Q : ℝ)^t))⁻¹ * block u I w.val) →
      ∀ {L : Finset R} {J : Fin I.card ↪ R}, Remaining I L J r →
      ∀ {A : Type} [Fintype A] (e : A ≃ (L → Q)) (X : Input Q A I.card)
        {b : ℕ} {v : Plan Q I.card}, Allowed p b v →
        let U := C.target e z J
        let m := ∑ ω, sampleProb p ω * mass (output v X ω)
        mass (bare U) = 1 ∧ m ≤ mass (bare X) ∧
        ‖cross (bare U) (bare X) - ∑ ω, (sampleProb p ω : ℂ) *
          cross (output (plain p) U ω) (output v X ω)‖^2 ≤
          I.card * Real.sqrt (b * (12^I.card / (Fintype.card Q : ℝ))) *
            (mass (bare X) - m) := by
  obtain ⟨p,hp,hn⟩ := density_law I hj N lower upper
  refine ⟨p,hn,?_⟩
  intro u unit cap z hz L J s A _ e X b v hv U m
  have hw (i) (h : i ∈ I) := zero_le_one.trans (lower i h)
  have cost := C.all_budgets p ht hi hp N hw hn.ge u unit cap z hz b le_rfl s e
  have E := adapted (Real.sqrt_nonneg _) hv U X cost
  rw [expected_mass,expected_inner] at E
  exact ⟨C.target_norm hi u unit z hz hj s e,E⟩

end Candidate.HalfCode
