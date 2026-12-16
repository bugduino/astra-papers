import PairScale
import CachePlan

/-! The search for the smallest radix and the field order run on the
same cell machine. The dimension bounds come from the growth lemmas. -/
namespace Hazard.Machine
open Cell Build Packing

variable {I : Type} {t : Task I} {m n : I → ℕ}
theorem Count.search (p : I → ℕ → Bool) (bound : Count t n) (fallback : Count t m)
    (test : ∀ {J : Type} {s : Task J} (a : Access s t) (v : J → ℕ), Count s v →
      (∀ j, v j < n (a j)) → Runs s (fun j => Cell.flag (p (a j) (v j)))) :
    Count t (fun i => ((List.range (n i)).find? (p i)).getD (m i)) := by
  let val (i : I) (l : List ℕ) := num ((l.find? (p i)).getD (m i))
  have L : Fits t (fun i => (List.range (n i)).length) := by simpa using bound.bound
  have E : Runs t (fun i => series num (List.range (n i))) := by
    apply (Runs.range bound).cast
    intro i
    apply congrArg line
    apply List.ext_getElem <;> simp
  have R : Runs t (fun i => val i ((List.range (n i)).foldr List.cons [])) := by
    apply Runs.fold (A:=fun _ => ℕ) (B:=fun _ => List ℕ)
      (fun i => List.range (n i)) (fun _ => num) val (fun _ => []) (fun _ => List.cons)
      E L fallback.read
    intro J s a x us hs u v
    have le (j : J) : x j < n (a j) :=
      List.mem_range.mp ((hs j).subset (by simp))
    have z := test a x ⟨u,(bound.bound.pull a).mono fun j => (le j).le⟩ le
    apply (Runs.cond z u v).cast
    intro j
    cases e : p (a j) (x j) <;> simp [e,val]
  constructor
  · exact R.cast fun i => congrArg (val i) (by
      induction List.range (n i) with
      | nil => rfl
      | cons x xs ih => exact congrArg (List.cons x) ih)
  · apply (bound.bound.plus fallback.bound).mono
    intro i
    cases e : (List.range (n i)).find? (p i) with
    | none => exact Nat.le_add_left _ _
    | some x =>
      exact (List.mem_range.mp (List.mem_of_find?_eq_some e)).le.trans (Nat.le_add_right _ _)

theorem Count.fixedPow (h : Count t m) (d : ℕ) : Count t (fun i => m i ^ d) := by
  induction d with
  | zero => simpa using (Count.const (t:=t) 1)
  | succ d ih => exact (ih.times h).cast (fun _ => (pow_succ _ _).symm)

theorem Count.radix (h : Count t m) (p : Fits t (fun i => 2^(2*m i)))
    (q : Fits t (fun i => (m i+1)^(m i))) :
    Count t (fun i => Naming.radix (m i)) := by
  apply Count.search (fun i => Naming.target (m i)) h.succ h
  intro J s a v u le
  have l := h.pull a
  have P := p.pull a
  have B := (Count.const 2).pow l (fun _ => by decide)
    (P.mono fun _ => Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  have D := (Count.const 2).pow ((Count.const 2).times l) (fun _ => by decide) P
  have R := l.succ.pow u (fun _ => Nat.succ_pos _)
    ((q.pull a).mono fun j => Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_of_lt_succ (le j)))
  apply (Runs.cond (B.le R) (R.le D) (Runs.literal (Cell.flag false))).cast
  intro j
  by_cases e : 2^m (a j) ≤ (m (a j)+1)^v j <;> simp [Naming.target,e]

open BinaryField

theorem Count.order (h : Count t m) :
    Count t (fun i => Fintype.card (Alphabet (m i))) := by
  have g := (Count.const 16).times (h.succ.fixedPow 5)
  have p (i : I) : 0 < 16*(m i+1)^5 := by positivity
  have w := (g.log p).succ
  have f := (Count.const 2).pow w (fun _ => by decide)
    (((Fits.const 2).times g.bound).mono fun i => (interval (p i)).2)
  exact f.cast fun i => (Elem.card (Elem.modulus (16*(m i+1)^5))).symm

#print axioms Count.order

end Hazard.Machine
