import Endomorphism
import From535

/-! Absolute diagonal transfer including arbitrary product right factors.
The matrix has the normalized scale of compressCols. Both sides of the
inequality are homogeneous of degree two. -/
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {R Q : Type} [Fintype R] [DecidableEq R] [Fintype Q] [DecidableEq Q] {r : ℕ}

theorem HalfCode.diagonal_full [AddCommGroup Q] (C : HalfCode R Q r) {I T : Finset R}
    (dis : Disjoint I T) (sz : I.card + T.card = r)
    (hc : ∀ u ∈ C.words, ∀ v ∈ C.words, u + v ∈ C.words)
    {s L : ℕ} {ε : ℝ} (h : FullBound C s (Fintype.card Q ^ (2*(r-I.card)) * L) ε)
    (D : I → Q → Q → ℂ) (x : (I → Q) × (↥Iᶜ → Q) → ℂ)
    (hx : x ∈ closure (sums ↥I ↥Iᶜ Q s L)) :
    let G := onColumns D ((C.cut dis sz).compressCols x)
    (∑ a, ‖G (a,a)‖)^2 ≤ ε * (Fintype.card Q : ℝ)^I.card * mass G := by
  have ct : Fintype.card (T → Q)^2 = Fintype.card Q ^ (2*(r-I.card)) := by
    rw [Fintype.card_fun,Fintype.card_coe,← pow_mul,show T.card*2 = 2*(r-I.card) by omega]
  rw [← ct] at h
  have cardI : (Fintype.card Q : ℝ)^I.card = (Fintype.card (I → Q) : ℝ) := by
    rw [Fintype.card_fun,Fintype.card_coe,Nat.cast_pow]
  dsimp only
  rw [cardI,← end_compress]
  apply Cut.diagonal_transfer
  apply pair_bound C dis sz h
  exact (C.cut dis sz).projector_cost (C.cut_additive dis sz hc) (C.size_cut sz) s L
    (end_cost D s L hx)

def Goal551Diagonal : Prop :=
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
       ∀ (D : I → Q → Q → ℂ),
       ∀ x ∈ closure (sums ↥I ↥Iᶜ Q ⌊(q : ℝ)^A⌋₊ ⌊(q : ℝ)^(c*(2*r))⌋₊),
        let Z := onColumns D ((C.cut dis sz).compressCols x)
        (∑ a, ‖Z (a,a)‖)^2 ≤ (q : ℝ)^((-2*c)*(2*r)) * (q : ℝ)^I.card * mass Z

theorem diagonal_from535 (prior : Goal535) : Goal551Diagonal := by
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
  intro G C I T dis sz hadd ht D x hx
  have H0 := zero_to_full C
    (H h (le_trans (le_max_left _ _) hh) C r ∅ hr (by simp [r]))
  have small := projection_budget hq slack ht
  have err := projection_exponent (r := r) hq hc.le slack
  have B := H0.relax small err
  have card : Fintype.card (Fin q) = q := Fintype.card_fin _
  have E := C.diagonal_full dis sz hadd
    (ε := (q : ℝ)^((-2*c)*(2*r))) (L := ⌊(q : ℝ)^(c*(2*r))⌋₊)
    (s := ⌊(q : ℝ)^A⌋₊) (by rw [card]; exact B) D x hx
  rw [card] at E
  exact E

end Candidate
