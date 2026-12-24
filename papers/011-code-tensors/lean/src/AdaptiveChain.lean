import PrefixCost

noncomputable section
namespace Candidate.Mask
open Finset
open scoped ComplexConjugate Classical
variable {Q A : Type} [Fintype Q] [Fintype A] {n b : ℕ}

theorem one_draw {I J : Type} [Fintype I] [Fintype J] (x y : I → ℂ) (P : Reject I)
    (Z : Draw I J) {κ : ℝ} (cost : mass (P.cut x) ≤ κ) :
    mass (Z.run (P.keep y)) ≤ mass y ∧
    ‖cross x y - cross (Z.run x) (Z.run (P.keep y))‖^2 ≤
      κ * (mass y - mass (Z.run (P.keep y))) := by
  let S : PairState := ⟨I,inferInstance,x,y⟩
  obtain ⟨le,E⟩ := S.one P Z
  exact ⟨le,E.trans (mul_le_mul_of_nonneg_right cost (sub_nonneg.mpr le))⟩

variable [DecidableEq Q] {p : Law}

theorem adapted {v : Plan Q n} {κ : ℝ} (hk : 0 ≤ κ) (hv : Allowed p b v)
    (U X : Input Q A n) (control : Budget p b κ n U) :
    mass (branch p v X) ≤ mass (bare X) ∧
    ‖cross (bare U) (bare X) - cross (branch p (plain p) U) (branch p v X)‖^2 ≤
      n * κ * (mass (bare X) - mass (branch p v X)) := by
  induction hv generalizing A with
  | start v =>
    rw [branch_mass_zero,branch_zero]
    simp
  | @step n v prior D hp hb ih =>
    rw [Budget] at control
    obtain ⟨le,E⟩ := ih (deferRow U) (deferRow X) control.1
    rw [defer_mass] at le E
    rw [defer_cross] at E
    have H := one_draw (branch p (plain p) (deferRow U)) (branch p v (deferRow X))
      (Reject.history (fun k => Letter.projector (D k) (hp k))) (stepDraw p) (control.2 D hp hb)
    rw [plan_step p X v D hp,plain_step p U,restore_mass,restore_cross] at H
    exact ⟨H.1.trans le,chain_error hk le H.1 E H.2⟩

theorem independent_iso (p : Law) (U X : Input Q A n) :
    cross (branch p (plain p) U) (branch p (plain p) X) =
    cross (bare U) (bare X) := by
  induction n generalizing A with
  | zero => exact branch_zero _ _ _ _ _
  | succ n ih =>
    have H := (stepDraw p).iso (branch p (plain p) (deferRow U)) (branch p (plain p) (deferRow X))
    rw [plain_step p U,plain_step p X,restore_cross,ih,defer_cross] at H
    exact H

end Candidate.Mask
