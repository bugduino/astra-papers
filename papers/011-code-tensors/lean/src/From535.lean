import EmptyCut
import Scale

/-! The quantitative core of the 535 to 551 implication. The only
estimate assumed in from535 is the specific arithmetic comparison
on code fibers in Goal535. -/
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {R Q : Type} [Fintype R] [DecidableEq R] [Fintype Q] [DecidableEq Q] {r : ℕ}

theorem FullBound.relax {C : HalfCode R Q r} {s L K : ℕ} {ε δ : ℝ}
    (h : FullBound C s L ε) (hk : K ≤ L) (he : ε ≤ δ) : FullBound C s K δ := by
  intro y hy
  have incl : {x : ArrayOn R Q | Arithmetic s K x} ⊆ {x | Arithmetic s L x} := by
    intro x hx
    obtain ⟨ι,fi,p,hl,hp,E⟩ := hx
    exact ⟨ι,fi,p,hl.trans hk,hp,E⟩
  exact (h y (closure_mono incl hy)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (mass_nn _)) (mass_nn _))

def ClosedUnder (G : AddCommGroup Q) (C : HalfCode R Q r) : Prop :=
  letI : AddCommGroup Q := G
  ∀ u ∈ C.words, ∀ v ∈ C.words, u + v ∈ C.words

/-- The asserted distance is for the normalized compressed matrix.
The alphabet can carry any additive group structure compatible with the code. -/
def Goal551 : Prop :=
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
       ∀ x ∈ closure (sums ↥I ↥Iᶜ Q ⌊(q : ℝ)^A⌋₊ ⌊(q : ℝ)^(c*(2*r))⌋₊),
        (1 - (q : ℝ)^((-2*c)*(2*r))) * (q : ℝ)^I.card ≤
          mass (Cut.eye (I → Q) - (C.cut dis sz).compressCols x)

theorem from535 (prior : Goal535) : Goal551 := by
  intro A hA
  obtain ⟨α,hα,t₀,h₀,_,H⟩ := prior A hA
  let c := α/8
  have hc : 0 < c := by unfold c; positivity
  have slack : 8*c ≤ α := by unfold c; linarith
  refine ⟨c,hc,max h₀ (t₀*t₀),?_⟩
  intro h hh
  let r := Nat.sqrt h
  let q := 2^(2*h)
  have hr : t₀ ≤ r := Nat.le_sqrt.mpr (le_trans (le_max_right _ _) hh)
  have hq : 1 ≤ q := by unfold q; exact Nat.one_le_pow _ _ (by decide)
  dsimp only
  intro G C I T dis sz hadd ht x hx
  have H0 := zero_to_full C
    (H h (le_trans (le_max_left _ _) hh) C r ∅ hr (by simp [r]))
  have small := projection_budget hq slack ht
  have err := projection_exponent (r := r) hq hc.le slack
  have B := H0.relax small err
  have card : Fintype.card (Fin q) = q := Fintype.card_fin _
  have E := C.full_compression dis sz hadd
    (show (0:ℝ) ≤ (q : ℝ)^((-2*c)*(2*r)) by positivity) (L := ⌊(q : ℝ)^(c*(2*r))⌋₊)
    (s := ⌊(q : ℝ)^A⌋₊) (by rw [card]; exact B) x hx
  rw [card] at E
  exact E

end Candidate
