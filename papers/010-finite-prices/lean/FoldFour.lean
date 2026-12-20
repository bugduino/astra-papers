import BankFour
import Folding
import Compile
namespace Astra.Cert.Ternary
noncomputable section
open Classical Finset
variable {X I : Type} {P : Pred X} {k t b a ell g l d D w : ℕ}

def finalV (D : ℕ) (z : Batch l k t b a d) (f : Fin l → Fin t → Wire X)
    (v : Fin b) (j : Fin l × Fin a) (x : X) :=
  ∑ i, ((z.H (v,z.p.slot j.1 (i,j.2))).val : ℤ) * foldV D z.c z.e (f j.1) (v,i) x

lemma final_value (D : ℕ) (z : Batch l k t b a d) (f : Fin l → Fin t → Wire X)
    (v : Fin b) (j : Fin l × Fin a) (x : X) :
    finalV D z f v j x =
    multiplier 256 ^ D * matrixTotal (z.data j.1) (fun i => f j.1 i x) (v,j.2) := by
  simp only [finalV,foldV,midV,preV,matrixTotal,raw,Batch.data,tap,Function.comp_apply,
    rankIx,valBit,Nat.cast_sum,Nat.cast_mul,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro u _
  ring

def batchCost (l k t b d D w : ℕ) :=
  l*foldCost k t b D w + b*(w+tensorCost d 4 w)

theorem final_cost (w : ℕ) (z : Batch l k t b a d) (f : Fin l → Fin t → Wire X)
    (h : ∀ x e, P x e → ∀ j i, Knows (f j i) x e)
    (ht : t ≤ 256^D) (hb : b*(2*k) ≤ 256^D) :
    Proves P (All (fun v => VectorOK w (finalV D z f v))) (batchCost l k t b d D w) := by
  let R := All (fun j => VectorOK w (foldV D z.c z.e (f j)))
  have hp (v) : Proves R (VectorOK w (finalV D z f v)) (w+tensorCost d 4 w) :=
    (z.p.packed_cost (fun a => (z.H (v,a)).val)
      (fun j => foldV D z.c z.e (f j.1) (v,j.2)) w).pre
      (fun _ _ hr j => hr j.1 (v,j.2))
  refine ((parallel _ (fun j => fold_cost w z.c z.e (f j)
    (P:=P) (fun x e hx => h _ _ hx j) ht hb)).next (parallel _ hp)).weaken ?_
  simp [batchCost]

#print axioms final_cost
#print axioms final_value
end
end Astra.Cert.Ternary
