import SixBudget
import PrefixCost

noncomputable section
namespace Candidate
open Finset
open scoped ComplexConjugate Classical
variable {R A Q : Type} [Fintype R] [DecidableEq R] [Fintype Q] [DecidableEq Q] [Fintype A]
variable {I L : Finset R} {n r t : ℕ}

namespace HalfCode
variable [Nonempty Q] (C : HalfCode R Q r) (p : Mask.Law)
variable (ht : 1 ≤ t) (hi : I.card+t=r)
    (N : R → ℝ) (hw : ∀ i ∈ I, 0 ≤ N i) (h : 1 ≤ ∏ i ∈ I, p.θ * N i)
    (u : R → Q → ℂ) (unit : ∀ i ∈ I, mass (u i) = 1)
    (cap : ∀ i ∈ I, ∀ b, ‖u i b‖^2 * N i ≤ 4)
    (z : ↥C.words → ℂ)
    (hz : ∀ w, ‖z w‖ = (Real.sqrt ((Fintype.card Q : ℝ)^t))⁻¹ * block u I w.val)

include ht hi hw h unit cap hz in
theorem six_budgets (b : ℕ) {J : Fin n ↪ R} (hn : n ≤ I.card) (s : Remaining I L J r)
    (v : A ≃ (L → Q)) :
    Mask.Budget p b (Real.sqrt (b * (6^(I.card-1) / (Fintype.card Q : ℝ)))) n
      (C.target v z J) := by
  induction n generalizing A L with
  | zero => rw [Mask.Budget]; trivial
  | succ n ih =>
    rw [Mask.Budget]
    constructor
    · rw [C.defer_target v z (s.fresh 0).2]
      exact ih (by omega) s.defer _
    intro D hp hb
    let a : ↥(∅ : Finset R) → Q := fun x => isEmptyElim x
    rw [Mask.deferred_branch,C.front_target v z a]
    let M := C.coded a (oneRow (J 0)) v z (removeFirst J)
    have he : Mask.energy M = 1 := (C.coded_energy a _ _ z (by omega) s.front).trans
      (C.weight_mass z hi u unit hz)
    have hl : Mask.SixSlices p n M (1 / Fintype.card Q) := by
      simpa only [card_empty,pow_zero,one_mul] using
        C.restricted_leaves p ht hi N hw h u unit cap z hz s.front
          (by simp only [card_singleton,card_empty]; omega) a (oneRow (J 0)) v
    exact Real.le_sqrt_of_sq_le
      (Mask.row_six p M (j := I.card-1) (by omega) he hl
        (fun k => Letter.projector (D k) (hp k)) D (fun _ => rfl) (by positivity) hb)

end HalfCode
end Candidate
