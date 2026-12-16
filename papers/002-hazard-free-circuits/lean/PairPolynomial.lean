import PairSquare

/-! Digit extraction by repeated halving, and evaluation of the
input name as a polynomial over the new field. -/
namespace Hazard.Machine
open Cell Build Tables Hash

variable {I J : Type} {t : Task I} {s : Task J} {m n k l w : I → ℕ}

open BinaryField

theorem Count.mod (h : Count t m) (k : Count t n) (pos : ∀ i, 0 < n i) :
    Count t (fun i => m i % n i) :=
  (h.sub (k.times (h.div k pos))).cast fun i => by have := Nat.mod_add_div (m i) (n i); omega

def halve (x : ℕ) := x/2

theorem Count.test (h : Count t m) (N : Count t n) :
    Runs t (fun i => Cell.flag ((m i).testBit (n i))) := by
  have B (x j : ℕ) : halve^[j] x ≤ x := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (Nat.div_le_self _ _).trans ih
  have H : Count t (fun i => halve^[n i] (m i)) := by
    refine ⟨?_,h.bound.mono fun _ => B ..⟩
    apply Runs.repeat n (fun i j => num (halve^[j] (m i))) N.read N.bound h.read
    intro J s a j _ _ u
    have Q := Count.mk u ((h.bound.pull a).mono fun _ => B ..)
    exact (Q.div (Count.const 2) (fun _ => by decide)).read.cast
      fun i => congrArg num (Function.iterate_succ_apply' halve (j i) (m (a i))).symm
  have E (x j : ℕ) : (halve^[j] x).testBit 0 = x.testBit j := by
    induction j generalizing x with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply,Nat.testBit_succ]
      exact ih _
  exact ((H.mod (Count.const 2) (fun _ => by decide)).eq (Count.const 1)).cast fun i =>
    congrArg Cell.flag ((Nat.testBit_zero _).symm.trans (E _ _))

variable {q : I → Modulus}

theorem FieldData.sum (h : FieldData t q) (L : Count t l) (f : ∀ i, Fin (l i) → Elem (q i))
    (each : ∀ {J : Type} {s : Task J} (a : Access s t) (j : ∀ i, Fin (l (a i))),
      Count s (fun i => (j i).val) → Runs s (fun i => elem (f (a i) (j i)))) :
    Runs t (fun i => elem (∑ j, f i j)) := by
  have H : Runs t (fun i => elem (((List.finRange (l i)).map (f i)).sum)) := by
    apply Runs.back (fun i r => elem ((r.map (f i)).sum)) (Runs.range L)
      (by simpa using L.bound) (h.zero.cast fun _ => by simp)
    intro J s a x p _ u v
    have N : Count s (fun j => (x j).val) := ⟨u,(L.bound.pull a).mono fun _ => (x _).isLt.le⟩
    exact ((h.pull a).add (each a x N) v).cast fun _ => by simp
  apply H.cast
  intro i
  rw [← List.sum_toFinset _ (List.nodup_finRange _)]
  rw [show (List.finRange (l i)).toFinset = Finset.univ by ext; simp]

theorem FieldData.evaluate {z : ∀ i, Elem (q i)} {x : ∀ i, Fin (n i)}
    (h : FieldData t q) (L : Count t l) (Z : Runs t (fun i => elem (z i)))
    (X : Count t (fun i => (x i).val)) :
    Runs t (fun i => elem (Tables.evaluate (z i) (x i) (l i))) := by
  simp only [Tables.evaluate,Naming.digits,Finset.sum_filter]
  apply h.sum L
  intro J s a j N
  have C := (X.pull a).test N
  apply (Runs.cond C ((h.pull a).pow (Z.pull a) N) (h.zero.pull a)).cast
  intro i
  split <;> rfl

#print axioms FieldData.evaluate

end Hazard.Machine
