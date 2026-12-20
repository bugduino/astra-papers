import IndexTensor
import FoldBlocks
namespace Astra.Build
noncomputable section
open Classical Finset Cert Finite
variable {X I : Type} {k t b a ell g l d D w : ℕ}

def tx (r d w : ℕ) := 6 + tensors r d w + 1+1
def fx (D w : ℕ) :=
  ((6 + stretch w + 1 + 1 + 1) + tx 512 D w + 1) + (stretch w+1+1+1) + 1+1

lemma hankel_steps {U V : Type} [Fintype U] {g : ℕ} (w : ℕ) (hg : 0 < g) (H : ℕ → ℤ)
    (p : U → ℕ) (q : V → ℕ) (hi : Function.Injective p)
    (hp : ∀ j, p j < g^d) (hq : ∀ k, q k < g^d) (f : U → X → ℤ) :
    (hankel w hg H p q hi hp hq f).steps ≤ tx (2*g) d w := by
  unfold hankel tx
  exact encoded_steps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

lemma as_steps (f : X → BitVec I) (i : I) (w : ℕ) :
    (asNum f i w).steps ≤ 6 := by
  simp only [asNum,Block.same_steps,Block.post_steps,Block.keep_steps]
  exact Nat.succ_le_succ (Nat.succ_le_succ (fixed_steps _ _ _))

lemma folded_steps (w : ℕ) (c e : Line k t b) (f : X → BitVec I) (p : Fin t → I)
    (ht : t ≤ 256^D) (hb : b*(2*k) ≤ 256^D) :
    (folded w c e f p ht hb).steps ≤ fx D w := by
  simp only [folded,Block.pad_steps,Block.next_steps,Block.input_steps,Block.par_steps,fx]
  refine Nat.succ_le_succ (Nat.succ_le_succ (Nat.add_le_add (Nat.succ_le_succ (Nat.add_le_add
    (Nat.succ_le_succ ?_) (hankel_steps _ _ _ _ _ _ _ _ _))) (Nat.succ_le_succ ?_)))
  · exact Finset.sup_le_iff.mpr (fun j _ => Nat.succ_le_succ (Nat.succ_le_succ
      (Nat.add_le_add (as_steps _ _ _) (scale_steps _ _ _))))
  · exact Finset.sup_le_iff.mpr (fun j _ => Nat.succ_le_succ (Nat.succ_le_succ (scale_steps _ _ _)))

lemma packed_steps {L J K : Type} [Fintype L] [Fintype J] [Fintype K] (p : Ternary.Pack L J K d)
    (H : Ternary.Address d → ℤ) (f : L × J → X → ℤ) (w : ℕ) :
    (packed p H f w).steps ≤ tx 4 d w := by
  simp only [packed,Block.same_steps,tx]
  exact encoded_steps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
#print axioms folded_steps
#print axioms packed_steps
end
end Astra.Build
