import CodeBlock
import Density

/-! All leaves of the trace recurrence come from the same weighted
code. The pins are on the formerly random rows. -/
noncomputable section
namespace Candidate.HalfCode
open Finset
open scoped Classical ComplexConjugate
variable {R Q : Type} [Fintype R] [DecidableEq R] [Fintype Q] [DecidableEq Q] [Nonempty Q]
variable {r n t : ℕ} (C : HalfCode R Q r) {I : Finset R}
variable (p : Mask.Law) (ht : 1 ≤ t) (hi : I.card+t=r)
    (low : 1 ≤ p.θ * Fintype.card Q)
    (N : R → ℝ) (hw : ∀ i ∈ I, 0 ≤ N i) (h : 1 ≤ ∏ i ∈ I, p.θ * N i)
    (u : R → Q → ℂ) (unit : ∀ i ∈ I, mass (u i) = 1)
    (cap : ∀ i ∈ I, ∀ b, ‖u i b‖^2 * N i ≤ 4)
    (z : ↥C.words → ℂ)
    (hz : ∀ w, ‖z w‖ = (Real.sqrt ((Fintype.card Q : ℝ)^t))⁻¹ * block u I w.val)

include ht hi low hw h unit cap hz in
theorem all_leaves {X Y : Type} [Fintype X] [Fintype Y] {K L P : Finset R} {J : Fin n ↪ R}
    (shape : Chart I K L P J r) (a : P → Q) (e : X ≃ (K → Q)) (v : Y ≃ (L → Q)) :
    Mask.OpSlices p n (C.coded a e v z J) (p.θ^P.card * (4^I.card / Fintype.card Q)) := by
  induction n generalizing X Y K L P with
  | zero =>
    rw [Mask.OpSlices,C.coded_empty]
    have count := shape.size
    have room := shape.room
    apply Mask.Operator.reindex
    exact C.slice_operator a ht shape.nonemptyK shape.nonemptyL (by omega) hi
      (by omega) shape.ki shape.li shape.kp shape.lp shape.ip p.pos.le p.bound low
      N hw h u unit cap (fun w => z w.val) (fun w => hz _)
  | succ n ih =>
    obtain ⟨_,jp,jk,jl⟩ := shape.fresh 0
    rw [Mask.OpSlices]
    refine ⟨?_,?_,?_⟩
    · rw [C.coded_left a e v z J jk]
      exact ih shape.left a _ v
    · rw [C.coded_right a e v z J jl]
      exact ih shape.right a e _
    · intro b
      rw [C.coded_fixed a e v z J jp]
      have E := ih shape.fixed (addPin a jp b) e v
      rw [card_insert_of_not_mem jp,pow_succ',mul_assoc] at E
      exact E

end Candidate.HalfCode
