import CodeFamily
import FromZero

/-! The two compression statements on the explicit evaluation family.
The ambient type Fin q has its own modular addition. Use the transported
field law explicitly for the additive-code hypotheses. -/
noncomputable section
namespace Candidate
open Finset
open scoped Classical

def familyCompression : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ c : ℝ, 0 < c ∧ ∃ h₀ : ℕ,
    ∀ h : ℕ, h₀ ≤ h → ∀ hp : 0 < h,
    let r := Nat.sqrt h
    let q := 2 ^ (2*h)
    let R := Fin (2*r)
    let Q := Fin q
    ∀ (I T : Finset R) (dis : Disjoint I T) (sz : I.card + T.card = r),
       ((r-I.card : ℕ) : ℝ) ≤ c*(2*r) →
       ∀ x ∈ closure (sums ↥I ↥Iᶜ Q ⌊(q : ℝ)^A⌋₊ ⌊(q : ℝ)^(c*(2*r))⌋₊),
        (1 - (q : ℝ)^((-2*c)*(2*r))) * (q : ℝ)^I.card ≤
          mass (Cut.eye (I → Q) - ((additiveExample hp).cut dis sz).compressCols x)

theorem at_family (prior : Goal551) : familyCompression := by
  intro A hA
  obtain ⟨c,hc,h₀,H⟩ := prior A hA
  refine ⟨c,hc,h₀,?_⟩
  intro h hh hp r q R Q I T dis sz ht x hx
  exact @H h hh ((alphabetField hp).toRing.toAddCommGroup) (additiveExample hp)
    I T dis sz (example_closed hp) ht x hx

def familyPin : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ c : ℝ, 0 < c ∧ ∃ h₀ : ℕ,
    ∀ h : ℕ, h₀ ≤ h → ∀ hp : 0 < h,
    let r := Nat.sqrt h
    let q := 2 ^ (2*h)
    let R := Fin (2*r)
    let Q := Fin q
    ∀ (I T : Finset R) (dis : Disjoint I T) (sz : I.card + T.card = r),
       ((r-I.card : ℕ) : ℝ) ≤ c*(2*r) →
       ∀ (P : Finset ↥I) (a : I → Q), P.card = I.card / 2 →
       ∀ x ∈ closure {y : ArrayOn ↥Iᶜ Q |
          Arithmetic ⌊(q : ℝ)^A⌋₊ ⌊(q : ℝ)^(c*(2*r))⌋₊ y},
       NearOrthogonal (pin P a (tiny q (2*r))) (((additiveExample hp).cut dis sz).compress x)
        ((q : ℝ)^((-2*c)*(2*r)))

theorem pin_at_family (prior : Goal552) : familyPin := by
  intro A hA
  obtain ⟨c,hc,h₀,H⟩ := prior A hA
  refine ⟨c,hc,h₀,?_⟩
  intro h hh hp r q R Q I T dis sz ht P a hP x hx
  exact @H h hh ((alphabetField hp).toRing.toAddCommGroup) (additiveExample hp)
    I T dis sz (example_closed hp) ht P a hP x hx

end Candidate
