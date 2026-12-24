import LeafPreserves
import LeafTile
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
open Net Box

/-- Apply the finite boundary comparison to the exact target in the
signed test. The extracted code and the signs may vary after the grid
size is set. The check is fixed solely by the plans and reference. -/
theorem signed_grid (ha : ∀ i, (F i).additive) (M : LinearHalf R A r)
    (hq : 1 < Fintype.card A) (o : Digits I ↪ ℕ) :
    ∃ D : Finset (Digits I), ∀ (m : ℕ) (C : HalfCode R A r) (σ : (R → A) → Bool),
      Preserves (edge (I:=Digits I) (m:=m))
        (((m+1)^Fintype.card (Digits I)-m^Fintype.card (Digits I)) *
          (Fintype.card (Digits I)-D.card))
        (fiberLift (expand F) (target C σ))
        (Net.indicator (Dual.port (support F ha M)) (fun _ => 1)) := by
  obtain ⟨D,H⟩ := preserves F ha M hq o
  refine ⟨D,?_⟩
  intro m C σ
  rw [← box_count D m]
  exact H m C _ _ (signed_image F C σ) (on_indicator _ _ (fun _ => norm_one))

end Plan
end Candidate.Row
