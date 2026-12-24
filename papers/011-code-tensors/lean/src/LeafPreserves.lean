import GridBound
import LeafVolume
noncomputable section
namespace Candidate.Row
open Finset
open scoped Classical
namespace Plan
variable {R A : Type} [Fintype R] [DecidableEq R] [AddCommGroup A] [Fintype A]
  [DecidableEq A] {S P I : R → Type} [∀ i, AddCommGroup (S i)]
  [∀ i, AddCommGroup (P i)] [∀ i, Fintype (S i)]
  (F : ∀ i, Plan A (S i) (P i) (I i)) {r : ℕ}
variable [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
open Net

/-- The nonzero ideal boundary and relative error use the very same
translations, wire signs, grid and unmodified dual code. -/
theorem preserves (ha : ∀ i, (F i).additive) (M : LinearHalf R A r)
    (hq : 1 < Fintype.card A) (o : Digits I ↪ ℕ) :
    ∃ D : Finset (Digits I), ∀ (m : ℕ) (C : HalfCode R A r)
      (u v : (Digits I → A) → ℂ), On (signal F C) u →
      On (Dual.port (support F ha M)) v →
        Preserves (edge (I:=Digits I) (m:=m)) (Fintype.card (Inputs (edge (m:=m)) D)) u v := by
  obtain ⟨D,H⟩ := box F ha M hq o
  refine ⟨D,?_⟩
  intro m C u v hu hv
  exact Net.preserves (edge (I:=Digits I) (m:=m)) (signal F C) (Dual.port (support F ha M)) D u v edge_inj hu hv (H m C)
end Plan
end Candidate.Row
