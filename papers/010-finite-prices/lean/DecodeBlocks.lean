import BlockFaces
namespace Astra.Build
noncomputable section
open Classical Finset Cert Finite
variable {I Q : Type} [Fintype I] [Fintype Q] {t k b a w D l W : ℕ}

def toGroup (c : BitVec (Q × Fin 15)) (j : Q × Fin 15) :=
  digitAt j.2.val (readBits (fun i => c (j.1,i)))

lemma toGroup_eq (G : Groups I Q) (hc : ∀ i, (G i).card ≤ 16384) (x) :
    toGroup ((groupData G hc).report x) = binWire G x := by
  funext j
  have sm : sumBits G x j.1 < 2^15 :=
    (card_filter_le _ _).trans_lt ((hc j.1).trans_lt (by decide))
  exact congrArg (fun n : ℕ => digitAt j.2.val n) (readBits_bits sm)

def toBank (D W : ℕ) (c : BitVec (Prefix Q l b a w)) :
    BitVec (Prefix Q l b a W) := Sum.elim (toGroup (c ∘ Sum.inl))
      (fun j => digitAt j.2.val
        (multiplier 256 ^ D * readBits (fun i => c (.inr (j.1,i)))))

lemma toBank_eq (G : Groups I Q) (hc : ∀ i, (G i).card ≤ 16384)
    (p : Routes I l t) (v : Fields l k t b a)
    (wide : t*(2*k)*(2*t^100)^4 < 2^w) (x) :
    toBank D W ((joined G hc p v wide).report x) = mixed G p v D W x := by
  funext j
  cases j with
  | inl j => exact congrFun (toGroup_eq G hc x) j
  | inr j =>
    have sm : viewSum p v x j.1 < 2^w := (matrix_bound _ _ _).trans_lt wide
    exact congrArg (fun n : ℕ => digitAt j.2.val (multiplier 256 ^ D * n)) (readBits_bits sm)

#print axioms toBank_eq
end
end Astra.Build
