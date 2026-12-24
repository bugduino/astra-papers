import RelativeBox
noncomputable section
namespace Candidate.Box
open Finset Filter
open scoped Classical ComplexConjugate

variable {A : Type} [Fintype A] [AddCommGroup A]

/-- Every interconnection of the expanded tiles with an arbitrary fixed
factor, with independent translations at the ports and signs on one end
of each internal wire. The translates and signs witness the bound for
the *same* retained patterns as in the count estimate. -/
def fits (u v : A → ℂ) (k : ℕ) {ι : Type} [Fintype ι] (T : Finset (ι → Bool))
    (ε : ℝ) :=
  ∀ (J : Type) [Fintype J] (L : J → Type) [∀ j, Fintype (L j)]
    (B : Type) [Fintype B] [AddCommGroup B] (b : B → ℂ)
    (E : Type) [Fintype E] (w : E → (∀ j, L j) → (ι → Fin k → A) × B),
    let f := attach (ideal (copies v k)) b
    let g := attach (approx (copies u k) (copies v k) T) b
    ∃ a σ, mass (boundary w f a σ - boundary w g a σ) ≤ ε * mass (boundary w f a σ)

theorem truncate_box (u v : A → ℂ) (hu : mass u = 1) (hv : mass v = 1)
    {d : ℝ} (hd : 0 ≤ d) (gap : d < ‖cross u v‖^2) :
    ∃ (k : ℕ) (ρ : ℝ), 0 < k ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ (ι : Type) [Fintype ι], ∃ T : Finset (ι → Bool),
      fits u v k T (ρ^Fintype.card ι) ∧
      (∀ a ∈ T, ∀ b, number a = number b → b ∈ T) ∧
      (∑ s ∈ T, weight (d^k) 1 s) ≤ ρ^Fintype.card ι ∧
      ∀ s ∈ T, ∀ U : Finset (ι → Bool), (∀ a ∈ U, number a = number s) →
        U.card * (d^k)^(number s) ≤ ρ^Fintype.card ι := by
  obtain ⟨k,ρ,hk,hr,hr',H⟩ := truncate u v hu hv hd gap
  refine ⟨k,ρ,hk,hr,hr',?_⟩
  intro ι fi
  obtain ⟨T,err,T1,T2,T3⟩ := H ι
  refine ⟨T,?_,T1,T2,T3⟩
  intro J fj L fl B fb gb b E fe w
  exact relative_error (ideal_mass ι (by rw [copies_mass,hv,one_pow])) err b w
end Candidate.Box
