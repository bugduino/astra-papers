import IndexFold
import CheckBlocks
import DualBlocks
namespace Astra.Build
noncomputable section
open Classical Finset Cert Finite
variable {X I : Type} {k t b a ell g l d D w : ℕ}
variable {Q : Type} [Fintype I] [Fintype Q] [Radix I] [Radix Q]

def groupSearch := 4 + 1 + linear 16384 15 + 1 + 1 + 1
def bankSearch (d D w : ℕ) :=
  groupSearch + (fx D w + 1 + (tx 4 d w + 1 + 1) + 1 + 1 + 1) + 5

lemma counted_steps (S : Finset I) (h : S.card ≤ 16384) :
    (counted S h).steps ≤ 4 + 1 + linear 16384 15 + 1 + 1 := by
  letI : Radix ↥S := byKey (Radix.key I) (Radix.inj _) S
  simp only [counted,Block.same_steps,Block.pad_steps,Block.next_steps,Block.keep_steps]
  refine Nat.succ_le_succ (Nat.succ_le_succ (Nat.add_le_add (Nat.succ_le_succ
    (fixed_steps _ _ _)) ((weighted_steps _ _ _ _ _ _).trans ?_)))
  rw [Fintype.card_coe]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

lemma group_steps (G : Groups I Q) (hc : ∀ j, (G j).card ≤ 16384) :
    (groups G hc).steps ≤ groupSearch :=
  Block.batch_steps _ _ (fun j => counted_steps _ (hc j))

lemma bank_steps (G : Groups I Q) (hc : ∀ j, (G j).card ≤ 16384)
    (p : Routes I l t) (z : Ternary.Batch l k t b a d) (w : ℕ)
    (ht : t ≤ 256^D) (hb : b*(2*k) ≤ 256^D) :
    (bank G hc p z w ht hb).steps ≤ bankSearch d D w := by
  simp only [bank,Block.join_steps,bankSearch]
  refine Nat.add_le_add_right (Nat.add_le_add (group_steps _ _) ?_) _
  simp only [table,Block.same_steps,Block.pad_steps,Block.post_steps,Block.next_steps,
    Block.par_steps,Block.input_steps]
  refine Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.add_le_add
    (Nat.succ_le_succ ?_) (Nat.succ_le_succ ?_))))
  · exact Finset.sup_le_iff.mpr (fun j _ => folded_steps _ _ _ _ _ _ _)
  · exact Finset.sup_le_iff.mpr (fun j _ => Nat.succ_le_succ (packed_steps _ _ _ _))
#print axioms bank_steps
end
end Astra.Build
