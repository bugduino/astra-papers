import Bank
import Compile
namespace Astra.Cert
noncomputable section
open Classical Finset
variable {X I : Type} {P : Pred X} {k t b a ell g l d D w : ℕ}

lemma val_known (f : Wire X) (w : ℕ) :
    Proves (Knows f) (Known w (fun x => valBit (f x))) w := by
  refine (digit_const (P:=Knows f) w 0).post ?_
  intro x e h h0 i hi
  cases i with
  | zero =>
    have he : (fun x => digitAt 0 (valBit (f x))) = f := by
      funext y
      cases f y <;> decide
    rw [he]
    exact h
  | succ i =>
    have he : (fun x => digitAt (i+1) (valBit (f x))) = fun _ => digitAt (i+1) 0 := by
      funext y
      cases f y <;> rfl
    rw [he]
    exact h0 _ hi

def rankIx (a : Fin b × Fin (2*k)) := start k a.1 + a.2.val

def preV (c : Line k t b) (f : Fin t → Wire X) (j : Fin t) (x : X) :=
  (readLine c j.val : ℤ)*valBit (f j x)

def midV (D : ℕ) (c e : Line k t b) (f : Fin t → Wire X)
    (i : Fin b × Fin (2*k)) (x : X) :=
  ∑ j : Fin t, (multiplier 256 ^ D * (readLine e (rankIx i + j.val) : ℤ)) * preV c f j x

def foldV (D : ℕ) (c e : Line k t b) (f : Fin t → Wire X)
    (i : Fin b × Fin (2*k)) (x : X) :=
  (readLine c (rankIx i) : ℤ) * midV D c e f i x

def foldCost (k t b D w : ℕ) :=
  t*(w+work w)+(w+tensorCost D 512 w)+b*(2*k)*work w

theorem fold_cost (w : ℕ) (c e : Line k t b) (f : Fin t → Wire X)
    (h : ∀ x e, P x e → ∀ i, Knows (f i) x e)
    (ht : t ≤ 256^D) (hb : b*(2*k) ≤ 256^D) :
    Proves P (VectorOK w (foldV D c e f)) (foldCost k t b D w) := by
  have hc (j) : Proves P (Known w (preV c f j)) (w+work w) := by
    refine (((val_known (f j) w).pre (R:=P) (fun x e hp => h x e hp j)).next
      (scale _ _ (readLine c j.val : ℤ))).weaken ?_
    unfold work
    omega
  have hh : Proves (VectorOK w (preV c f)) (VectorOK w (midV D c e f)) (w+tensorCost D 512 w) :=
    hankel_cost w (g:=256) (by decide) (fun i => (readLine e i : ℤ))
      Fin.val rankIx Fin.val_injective (fun i => i.isLt.trans_le ht)
      (fun i => (start_full i.1 i.2).trans_le hb) _
  have hf (i) : Proves (VectorOK w (midV D c e f)) (Known w (foldV D c e f i)) (work w) := by
    refine ((scale (midV D c e f i) w (readLine c (rankIx i) : ℤ)).pre
      (R:=VectorOK w (midV D c e f)) (fun _ _ h => h i)).weaken ?_
    unfold work
    omega
  refine (((parallel _ hc).next hh).next (parallel _ hf)).weaken ?_
  simp [foldCost]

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
  l*foldCost k t b D w + b*(w+tensorCost d 5 w)

theorem final_cost (w : ℕ) (z : Batch l k t b a d) (f : Fin l → Fin t → Wire X)
    (h : ∀ x e, P x e → ∀ j i, Knows (f j i) x e)
    (ht : t ≤ 256^D) (hb : b*(2*k) ≤ 256^D) :
    Proves P (All (fun v => VectorOK w (finalV D z f v))) (batchCost l k t b d D w) := by
  let R := All (fun j => VectorOK w (foldV D z.c z.e (f j)))
  have hp (v) : Proves R (VectorOK w (finalV D z f v)) (w+tensorCost d 5 w) :=
    (z.p.packed_cost (fun a => (z.H (v,a)).val)
      (fun j => foldV D z.c z.e (f j.1) (v,j.2)) w).pre
      (fun _ _ hr j => hr j.1 (v,j.2))
  refine ((parallel _ (fun j => fold_cost w z.c z.e (f j)
    (P:=P) (fun x e hx => h _ _ hx j) ht hb)).next (parallel _ hp)).weaken ?_
  simp [batchCost]

#print axioms final_cost
#print axioms final_value
end
end Astra.Cert
