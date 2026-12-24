import ExtraSlots
import RealDetector
import BlockSpan
import Uniform532
noncomputable section
namespace Candidate
open Finset
open scoped Classical InnerProductSpace
variable {R A V : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]
  [Fintype V] {r s K : ℕ} {c η : ℝ} (C : HalfCode R A r)

def realCode : EuclideanSpace ℝ (R → A) :=
  (WithLp.linearEquiv 2 ℝ ((R → A) → ℝ)).symm (fun w => if w ∈ C.words then 1 else 0)

theorem code_complex : complexify _ (realCode C) = codeArray C := by
  ext1 w
  change Complex.ofReal (if w ∈ C.words then (1:ℝ) else 0) = _
  by_cases hw : w ∈ C.words <;> simp [hw,codeArray]

theorem code_real_mass : ‖realCode C‖^2 = (Fintype.card A : ℝ)^r := by
  rw [← real_mass,code_complex,C.indicator_mass]

theorem detector533 [Nonempty A] (H : HalfComparison C s K c η)
    (hn : 0 ≤ η) (hη : η < 1)
    (x : V → ArrayOn R A) (hx : ∀ i, x i ∈ closure (individual R A s))
    (size : Fintype.card V ≤ K) (cap : Finset R → ℕ)
    (b : ∀ S : Finset R, Fin (cap S) → ArrayOn ↥S A)
    (cost : ∀ S, cap S ≤ allowance (Fintype.card A) c S) :
    let W := generated x ⊔ blockSpan cap b
    ∃ u : EuclideanSpace ℝ (R → A), ‖u‖ = 1 ∧
        Real.sqrt ((1-η)*(Fintype.card A : ℝ)^r) ≤ ⟪realCode C,u⟫_ℝ ∧
        (∀ y, complexify _ y ∈ W → ⟪y,u⟫_ℝ = 0) ∧
        ∀ y z : EuclideanSpace ℝ (R → A), complexify _ z ∈ W → |⟪y,u⟫_ℝ| ≤ ‖y-z‖ := by
  intro W
  rw [← code_real_mass C]
  have pos : 0 < ‖realCode C‖^2 := by rw [code_real_mass]; positivity
  have ne : realCode C ≠ 0 := by intro e; simp [e] at pos
  apply detect_span _ W hn hη ne
  intro y hy
  rw [code_complex]
  apply H y
  have E := add_span x hx size (blockSpan cap b)
    (fun z hz => (block_per_cut cap b hz).enlarge cost) hy
  exact E
end Candidate
