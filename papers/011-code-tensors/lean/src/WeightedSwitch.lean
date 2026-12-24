import ColumnSwitch
import MeanDegree
import MeanPack
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {R A V : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]
  [AddCommGroup A] [Fintype V] [DecidableEq V] {r : ℕ}

namespace Switch
variable {M : LinearHalf R A r} {Tag : Type} [Fintype Tag] (P : Switch M Tag)

def loss (R Tag : Type) [Fintype R] [DecidableEq R] [Fintype Tag] : ℝ :=
  2 * (2 * (maxMean R Tag : ℝ) + 2)

include P in
theorem weighted {x : V → R → A} (h : Separates r x)
    (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ C : HalfCode R A r, ∃ U : Finset V, (∀ i ∈ U, x i ∈ C.words) ∧
        ∑ i, w i ≤ loss R Tag * ∑ i ∈ U, w i := by
  let e (π : Scramble R A) (i j : V) := P.Clash (twist π (x i)) (twist π (x j))
  have sym : ∀ π i j, e π i j → e π j i := by
    rintro π i j ⟨z,hz,a,b⟩
    exact ⟨z,hz,b,a⟩
  obtain ⟨π,U,hU,W⟩ := mean_pack e sym w hw (maxMean R Tag) (P.total_degree h)
  obtain ⟨C,hC⟩ := P.complete U x π hU
  exact ⟨C,U,hC,W⟩

include P in
theorem sum_pack (D : Finset (R → A)) (h : Separates r (fun x : ↥D => x.val))
    (w : (R → A) → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ C : HalfCode R A r, ∑ x ∈ D, w x ≤ loss R Tag * ∑ x ∈ C.words, w x := by
  obtain ⟨C,U,hU,W⟩ := P.weighted h (fun i => w i.val) (fun i => hw _)
  refine ⟨C,?_⟩
  rw [← sum_attach D]
  apply W.trans
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ loss R Tag by unfold loss; positivity)
  rw [← sum_image (f := w) (g := fun i : ↥D => i.val) Subtype.val_injective.injOn]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hU) (fun i _ _ => hw i)

end Switch

/-- This cost depends only on the base alphabet and number of rows. -/
def packingLoss (R A : Type) [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A] : ℝ :=
  Switch.loss R (LinearHalf.Tags R A)

omit [AddCommGroup A] in
theorem packingLoss_pos : 0 < packingLoss R A := by
  unfold packingLoss Switch.loss
  positivity

namespace LinearHalf
variable (M : LinearHalf R A r)

include M in
/-- Any partial half-code on any power of the base alphabet gives a
full half-code on that same alphabet, preserving a fixed fraction of
any nonnegative weight. No consistency across powers is required. -/
theorem pack {B : Type} [Fintype B] [DecidableEq B] (D : Finset (R → B → A))
    (h : Separates r (fun x : ↥D => x.val))
    (w : (R → B → A) → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ C : HalfCode R (B → A) r, ∑ x ∈ D, w x ≤ packingLoss R A * ∑ x ∈ C.words, w x := by
  obtain ⟨S,_,hs⟩ := exists_subset_card_eq
    (s := (univ : Finset R)) (n := r) (by rw [card_univ,M.size]; omega)
  exact (M.switch B S hs).sum_pack D h w hw

end LinearHalf
end Candidate
