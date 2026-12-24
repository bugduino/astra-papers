import Positive

noncomputable section
namespace Candidate
open Finset
open scoped Classical

/-- Only the signed special case of the zero-price test needed by 552. -/
def GoalZero : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ β : ℝ, 0 < β ∧ ∃ m₀ h₀ : ℕ,
    ∀ h : ℕ, h₀ ≤ h →
    let r := Nat.sqrt h
    let q := 2 ^ (2*h)
    let R := Fin (2*r)
    let Q := Fin q
    ∀ [G : AddCommGroup Q] (C : HalfCode R Q r) (I : Finset R),
       ClosedUnder G C → I.card ≤ r → m₀ ≤ Iᶜ.card →
       ∀ (P : Finset ↥I) (a : I → Q), P.card = I.card / 2 →
       ZeroTest C I P a ⌊(q : ℝ)^A⌋₊ ⌊(q : ℝ)^(β*Iᶜ.card)⌋₊
        ((q : ℝ)^((-2*β)*Iᶜ.card))

def Goal552 : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ c : ℝ, 0 < c ∧ ∃ h₀ : ℕ,
    ∀ h : ℕ, h₀ ≤ h →
    let r := Nat.sqrt h
    let q := 2 ^ (2*h)
    let R := Fin (2*r)
    let Q := Fin q
    ∀ [G : AddCommGroup Q] (C : HalfCode R Q r)
      (I T : Finset R) (dis : Disjoint I T) (sz : I.card + T.card = r),
       ClosedUnder G C → ((r-I.card : ℕ) : ℝ) ≤ c*(2*r) →
       ∀ (P : Finset ↥I) (a : I → Q), P.card = I.card / 2 →
       ∀ x ∈ closure {y : ArrayOn ↥Iᶜ Q |
          Arithmetic ⌊(q : ℝ)^A⌋₊ ⌊(q : ℝ)^(c*(2*r))⌋₊ y},
       NearOrthogonal (pin P a (tiny q (2*r))) ((C.cut dis sz).compress x)
        ((q : ℝ)^((-2*c)*(2*r)))

theorem from_zero (prior : GoalZero) : Goal552 := by
  intro A hA
  obtain ⟨β,hβ,m₀,h₀,H⟩ := prior A hA
  let c := min (β/8) (1/8)
  have hc : 0 < c := by unfold c; positivity
  have hb : 8*c ≤ β := by linarith [show c ≤ β/8 from min_le_left _ _]
  have hu : 6*c ≤ 1 := by linarith [show c ≤ 1/8 from min_le_right _ _]
  obtain ⟨k,hk⟩ := exists_nat_gt (1/(8*c))
  let M := max m₀ k
  refine ⟨c,hc,max (max 1 h₀) (M*M),?_⟩
  intro h hh r q R Q G C I T dis sz hadd ht P a hP x hx
  have hl : max 1 h₀ ≤ h := (le_max_left _ _).trans hh
  have h1 : 1 ≤ h := (le_max_left _ _).trans hl
  have hr : M ≤ r := Nat.le_sqrt.mpr ((le_max_right _ _).trans hh)
  have hq : 4 ≤ q := by
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ 2*h by omega)
  have m : m₀ ≤ Iᶜ.card := ((le_max_left _ _).trans hr).trans (C.enough I (by omega))
  have kn : (k : ℝ) ≤ r := by exact_mod_cast (show k ≤ r from (le_max_right _ _).trans hr)
  have big : 1 ≤ 4*c*(2*r) := by
    have := (div_le_iff₀ (by positivity : 0 < 8*c)).mp (hk.le.trans kn)
    linarith
  have test := @H h ((le_max_right _ _).trans hl) G C I hadd (by omega) m P a hP
  have card : Fintype.card Q = q := Fintype.card_fin _
  have E := C.positive_pin dis sz hadd P a (s := ⌊(q : ℝ)^A⌋₊) (by rw [card]; exact hq)
    hc hb hu big ht (by rw [card]; exact test) x (by rw [card]; exact hx)
  rw [card] at E
  exact E

end Candidate
