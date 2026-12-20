import Encode10
namespace Astra.Build
noncomputable section
open Classical Finset Cert Finite
variable {X I : Type} {k t b a ell g l d D w : ℕ}

def asNum (f : X → BitVec I) (i : I) (w : ℕ) :
    Num f w (fun x => valBit (f x i)) w := by
  let p := fun j : Fin w => if j.val = 0 then Sum.inl i else Sum.inr j
  refine ((fixed f w 0).keep.post p).same (fun _ => rfl) ?_
  intro x; funext j
  rcases j with ⟨j,hj⟩
  cases j with
  | zero =>
    change f x i = digitAt 0 (valBit (f x i))
    cases f x i <;> decide
  | succ i =>
    simp [p,digits,digitAt]
    cases f x _ <;> rfl

def folded (w : ℕ) (c e : Line k t b) (f : X → BitVec I) (p : Fin t → I)
    (ht : t ≤ 256^D) (hb : b*(2*k) ≤ 256^D) :
    Vec f w (foldV D c e (fun j x => f x (p j))) (foldCost k t b D w) := by
  let v := fun j x => f x (p j)
  let pre (j : Fin t) : Num f w (preV c v j) (w+work w) := by
    refine ((asNum f (p j) w).next (mulBy _ w (readLine c j.val : ℤ))).weaken ?_
    unfold work; omega
  let mid : Vec (vec w (preV c v)) w (midV D c e v) (w+tensorCost D 512 w) :=
    hankel w (g:=256) (by decide) (fun i => (readLine e i : ℤ))
      Fin.val rankIx Fin.val_injective (fun i => i.isLt.trans_le ht)
      (fun i => (start_full i.1 i.2).trans_le hb) _
  let post (i) : Num (vec w (midV D c e v)) w (foldV D c e v i) (work w) := by
    refine ((mulBy (midV D c e v i) w (readLine c (rankIx i) : ℤ)).inputs
      _ (fun j => (i,j)) (fun _ => rfl)).weaken ?_
    unfold work; omega
  refine (((Block.batch (Radix.enum _) pre).next mid).next
    (Block.batch (Radix.enum _) post)).weaken ?_
  simp [foldCost]

open Cert.Ternary
instance smallRadix : Radix Ternary.Sym := ⟨_,Fintype.equivFin _⟩

def packed {L J K : Type} [Fintype L] [Fintype J] [Fintype K] (p : Ternary.Pack L J K d)
    (H : Ternary.Address d → ℤ) (f : L × J → X → ℤ) (w : ℕ) :
    Vec (vec w f) w (fun a : L × K => fun x => ∑ j, H (p.slot a.1 (j,a.2)) * f (a.1,j) x)
      (w + tensorCost d 4 w) := by
  let M := fun a b => kernel Ternary.leaf (fun y i => Ternary.leaf i y) Ternary.coeff H (p.dst a) (p.src b)
  have he (a : L × K) (x : X) :
      (∑ b, M a b * f b x) = ∑ j, H (p.slot a.1 (j,a.2)) * f (a.1,j) x := by
    rw [Fintype.sum_prod_type,sum_eq_single a.1]
    · apply sum_congr rfl
      intro i _
      unfold M Ternary.Pack.dst Ternary.Pack.src Ternary.Pack.slot
      rw [Ternary.on_diag]
    · intro l _ hl
      apply sum_eq_zero
      intro j _
      unfold M Ternary.Pack.dst Ternary.Pack.src
      rw [Ternary.off_diag _ _ _ (p.equal _ _) (fun h => hl (p.distinct h.symm)),zero_mul]
    · simp
  let h := encoded Ternary.leaf (fun y i => Ternary.leaf i y) Ternary.coeff H p.src p.dst p.src_inj
    (r:=4) (by simp [Ternary.Sym]) (by simp [Ternary.Sym]) (by simp [Ternary.Sym]) (by decide) M (fun _ _ => rfl) f w
  refine h.same (fun _ => rfl) ?_
  intro x; funext i; exact congrArg (digitAt i.2.val) (he i.1 x)
#print axioms packed
#print axioms folded
end
end Astra.Build
