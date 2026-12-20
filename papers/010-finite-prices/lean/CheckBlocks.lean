import FoldBlocks
namespace Astra.Build
noncomputable section
open Classical Finset Cert Finite
variable {I Q : Type} [Fintype I] [Fintype Q] [Radix I] [Radix Q]
  {k t b a ell g l d D w : ℕ}
set_option maxHeartbeats 800000

def counted (S : Finset I) (cap : S.card ≤ 16384) :
    Num (id : BitVec I → BitVec I) 15 (fun x => ((S.filter fun i => x i).card:ℤ))
      groupCost := by
  letI : Radix ↥S := byKey (Radix.key I) (Radix.inj _) S
  let f := fun x : BitVec I => Sum.elim x (digits 15 (fun _ => 0) x)
  let p := fun (i : S) (j : Fin 15) => if j.val = 0 then Sum.inl i.val else Sum.inr j
  let v := fun (i : S) (x : BitVec I) => valBit (x i.val)
  have he (i) (x) : f x ∘ p i = digits 15 (v i) x := by
    funext j
    rcases j with ⟨j,hj⟩
    cases j with
    | zero =>
      change x i.val = digitAt 0 (valBit (x i.val))
      cases x i.val <;> decide
    | succ j =>
      simp [p,f,digits,digitAt,v]
      cases x i.val <;> rfl
  let step := weighted f 15 v (fun _ => 1) p he
  let run := (fixed (id : BitVec I → BitVec I) 15 0).keep.next step
  refine (run.weaken (by unfold groupCost; rw [Fintype.card_coe]; gcongr :
    15+(15+Fintype.card S*work 15) ≤ groupCost)).same (fun _ => rfl) ?_
  intro x; funext j; apply congrArg (digitAt j.val)
  simp only [one_mul,v]
  rw [Finset.sum_coe_sort S (fun i => valBit (x i))]
  simp [valBit,←sum_filter]

def groups (G : Groups I Q) (hc : ∀ j, (G j).card ≤ 16384) :
    Block (id : BitVec I → BitVec I) (binWire G) (Fintype.card Q*groupCost) :=
  Block.batch (Radix.enum _) (fun j => counted (G j) (hc j))

def table (p : Routes I l t) (z : Ternary.Batch l k t b a d) (w : ℕ)
    (ht : t ≤ 256^D) (hb : b*(2*k) ≤ 256^D) :
    Vec (id : BitVec I → BitVec I) w
      (fun j : Row l b a => fun x => multiplier 256 ^ D * viewSum p z.data x j)
      (Ternary.batchCost l k t b d D w) := by
  let f := fun j u (x : BitVec I) => x (p j u)
  let step := fun j => folded w z.c z.e (id : BitVec I → BitVec I) (p j) ht hb
  let first := Block.batch (Radix.enum _) step
  let mid (x : BitVec I) (j : Fin l × (Fin b × Fin (2*k)) × Fin w) :=
    vec w (foldV D z.c z.e (f j.1)) x j.2
  let last (u : Fin b) : Vec mid w (Ternary.finalV D z f u) (w+tensorCost d 4 w) :=
    (packed z.p (fun v => (z.H (u,v)).val)
      (fun j => foldV D z.c z.e (f j.1) (u,j.2)) w).inputs mid
      (fun j => (j.1.1,(u,j.1.2),j.2)) (fun _ => rfl)
  let result := first.next (Block.batch (Radix.enum _) last)
  refine ((result.post (fun j : Row l b a × Fin w => (j.1.1,j.1.2,j.2))).weaken ?_).same
    (fun _ => rfl) ?_
  · simp [Ternary.batchCost]
  · intro x; funext j
    exact congrArg (digitAt j.2.val) (Ternary.final_value D z f j.1.1 j.1.2 x)

def bank (G : Groups I Q) (hc : ∀ j, (G j).card ≤ 16384)
    (p : Routes I l t) (z : Ternary.Batch l k t b a d) (w : ℕ)
    (ht : t ≤ 256^D) (hb : b*(2*k) ≤ 256^D) :
    Block (id : BitVec I → BitVec I) (mixed G p z.data D w)
      (Fintype.card Q*groupCost + Ternary.batchCost l k t b d D w) :=
  (groups G hc).join (table p z w ht hb)
#print axioms bank
end
end Astra.Build
