import IndexScale
import Encode10
namespace Astra.Build
noncomputable section
open Classical Finset
variable {X I J K L Y : Type} {n m : ℕ}
variable {f : X → BitVec I} {g : X → BitVec J} {h : X → BitVec K}
open Cert
variable {w : ℕ} {a b : X → ℤ}

open Finite
variable {d r : ℕ}

namespace Block
@[simp] lemma par_steps [Fintype L] (e : L ≃ Fin (Fintype.card L)) {v : L → X → BitVec J}
    (bs : ∀ l, Block f (v l) n) :
    (batch e bs).steps = (univ.sup (fun i => (bs i).steps)) + 1 := rfl
end Block

def layer (r d w : ℕ) := 2+d*(linear r w+6)
def tensors (r d w : ℕ) := layer r d w + (stretch w+3) + 1 + layer r d w + 2
variable [Fintype J] [Fintype K] [Radix J] [Radix K]
lemma transform_steps (w : ℕ) (a : K → J → ℤ)
    (hj : Fintype.card J ≤ r) (hk : Fintype.card K ≤ r)
    (d : ℕ) (f : (Fin d → J) → X → ℤ) :
    (transformBy w a hj hk d f).steps ≤ layer r d w := by
  induction d with
  | zero => simp [transformBy,Block.select,Block.same,Block.weaken,layer]
  | succ d ih =>
    rw [transformBy]
    simp only [Block.same_steps,Block.pad_steps,Block.next_steps,Block.input_steps,Block.par_steps]
    have bound : linear (Fintype.card J) w ≤ linear r w :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _
    have eq : layer r (d+1) w = (layer r d w+1+1)+(linear r w+1+1)+1+1 := by unfold layer; ring
    rw [eq]
    refine Nat.succ_le_succ (Nat.succ_le_succ (Nat.add_le_add (Nat.succ_le_succ ?_)
      (Nat.succ_le_succ ?_)))
    · exact Finset.sup_le_iff.mpr (fun j _ => Nat.succ_le_succ (ih _))
    · exact Finset.sup_le_iff.mpr (fun y _ => Nat.succ_le_succ
        ((weighted_steps _ _ _ _ _ _).trans bound))

variable {A : Type} [Fintype A] [Radix A]
lemma sandwich_steps (w : ℕ) (a : A → J → ℤ) (b : K → A → ℤ)
    (q : (Fin d → A) → ℤ) (f : (Fin d → J) → X → ℤ)
    (hj : Fintype.card J ≤ r) (ha : Fintype.card A ≤ r) (hk : Fintype.card K ≤ r) (hr : 0 < r) :
    (sandwich w a b q f hj ha hk hr).steps ≤ tensors r d w := by
  simp only [sandwich,Block.pad_steps,Block.next_steps,Block.input_steps,Block.par_steps,tensors]
  refine Nat.succ_le_succ (Nat.succ_le_succ (Nat.add_le_add
    (Nat.succ_le_succ (Nat.add_le_add (transform_steps _ _ _ _ _ _) ?_))
    (transform_steps _ _ _ _ _ _)))
  exact Nat.succ_le_succ (Finset.sup_le_iff.mpr (fun i _ =>
    Nat.succ_le_succ (Nat.succ_le_succ (scale_steps _ _ _))))

variable {B U V : Type} [Fintype B] [Fintype U]
lemma embed_steps (p : U → J) (hp : Function.Injective p) (f : U → X → ℤ) (w : ℕ) :
    (embedBlock p hp f w).steps ≤ 6 := by
  simp only [embedBlock,Block.post_steps,Block.keep_steps,Block.same_steps]
  exact Nat.succ_le_succ (Nat.succ_le_succ (fixed_steps _ _ _))

lemma encoded_steps (a : A → J → ℤ) (b : K → A → ℤ) (c : A → B → ℤ)
    (H : (Fin d → B) → ℤ) (p : U → Fin d → J) (q : V → Fin d → K)
    (hp : Function.Injective p) (hj : Fintype.card J ≤ r) (ha : Fintype.card A ≤ r)
    (hk : Fintype.card K ≤ r) (hr : 0 < r)
    (M : V → U → ℤ) (same : ∀ i j, kernel a b c H (q i) (p j) = M i j)
    (f : U → X → ℤ) (w : ℕ) :
    (encoded a b c H p q hp hj ha hk hr M same f w).steps ≤ 6 + tensors r d w + 1+1 := by
  simp only [encoded,Block.post_steps,Block.same_steps,Block.next_steps]
  exact Nat.succ_le_succ (Nat.succ_le_succ
    (Nat.add_le_add (embed_steps _ _ _ _) (sandwich_steps _ _ _ _ _ _ _ _ _)))
#print axioms encoded_steps
end
end Astra.Build
