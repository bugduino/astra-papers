import LayoutRef

/-! Compile occurrence splitting and all chain rows, starting only
from arities, signs, symbol equality and the source row count. -/
namespace Study003.Stacks.Layout
open Fast Graph Stream Compiler
variable {A : Type} [Size A] [Wire A] {V : A → Type} [∀ a, DecidableEq (V a)]
  {s : ∀ a, V a} {xs : ∀ a, List (Emit.Row (V a))}

namespace Named
theorem copy (h : Named s xs) :
    Fast (fun z : A × Place => copyRef (s z.1) (xs z.1) z.2.1 z.2.2) := by
  have i : Fast (fun z : A × Place => z.2.1) := second.trans first
  have j : Fast (fun z : A × Place => z.2.2) := second.trans second
  have col : Fast (fun z : A × Place => column (getRow (s z.1) (xs z.1) z.2.1) z.2.2) :=
    ((j.lt ((first.pair i).trans h.arity)).cond j (const zero)).cast fun _ => by simp [column]
  have p := ((first.pair i).trans (scan_starts (rs:=fun a => wordsOf (xs a)) h.wordsWidth)).plus col
  have q := (i.trans inc).pair j
  have a := first.pair q
  exact q.pair (minimum ((a.pair p).trans h.countBefore) (a.trans h.copies))

theorem edge (h : Named s xs) :
    Fast (fun z : A × Place => edgeRef (xs z.1) z.2.1 z.2.2) := by
  have i : Fast (fun z : A × Place => z.2.1) := second.trans first
  have j : Fast (fun z : A × Place => z.2.2) := second.trans second
  have v := (first.pair i).trans h.edgePlace
  have r := (first.pair (v.trans first)).trans h.loc
  have t := v.trans second
  exact (r.pair ((j.eq (const (lit 1))).cond (t.trans inc) t)).cast fun _ => by simp [edgeRef]

theorem lastRef (h : Named s xs) :
    Fast (fun x => signRef (s x) (xs x)) := by
  have p : Fast (fun _ : A => ((0,0) : Place)) := (const zero).pair (const zero)
  exact p.pair ((same.pair p).trans h.copies)

theorem pointer (h : Named s xs) :
    Fast (fun z : A × Place => namedRef (s z.1) (xs z.1) z.2) := by
  have r : Fast (fun z : A × Place => z.2.1) := second.trans first
  have j : Fast (fun z : A × Place => z.2.2) := second.trans second
  have i := r.trans dec
  have d := i.minus (first.trans h.len)
  have e := (first.pair (d.pair j)).trans h.edge
  have c := (first.pair (i.pair j)).trans h.copy
  have v := (d.lt (first.trans h.edgeCount)).cond e (first.trans h.lastRef)
  have u := (i.lt (first.trans h.len)).cond c v
  exact ((r.eq (const zero)).cond (first.trans h.lastRef) u).cast fun _ => by simp [namedRef]

theorem detail (h : Named s xs) (j : ℕ) :
    Fast (fun z : A × ℕ => details (s z.1) (xs z.1) z.2 j) := by
  have i : Fast (fun z : A × ℕ => z.2) := second
  have d := i.minus (first.trans h.len)
  have b := (const (A:=A × ℕ) (lit 2)).pair (const (flag (decide (j ≠ 1))))
  have e := (d.lt (first.trans h.edgeCount)).cond b ((const (lit 1)).pair (const (flag true)))
  exact ((i.lt (first.trans h.len)).cond (h.arity.pair (h.sign j)) e).cast
    fun _ => by simp [details]

theorem compareRefs (h : Named s xs) (i : ∀ a, DecidableEq (Tag (repeatCount (xs a)))) :
    letI := i
    Fast (fun z : (A × Place) × Place =>
      decide (atName (lastCopy (xs z.1.1) (s z.1.1)) (normalizeRows (xs z.1.1)) z.1.2 =
        atName (lastCopy (xs z.1.1) (s z.1.1)) (normalizeRows (xs z.1.1)) z.2)) := by
  letI := i
  have a : Fast (fun z : (A × Place) × Place => z.1.1) := first.trans first
  have r := (show Fast (fun z : (A × Place) × Place => z.1) from first).trans h.pointer
  have t := (a.pair second).trans h.pointer
  have eq := ((a.pair (r.trans first)).pair (t.trans first)).trans h.equal
  apply (eq.both ((r.trans second).eq (t.trans second))).cast
  rintro ⟨⟨x,p⟩,q⟩
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  rw [← project_inj.eq_iff,ref_ok,ref_ok]
  simp only [decodeRef,Prod.mk.injEq]

theorem normalize (h : Named s xs) [∀ a, DecidableEq (Tag (repeatCount (xs a)))] :
    Named (V:=fun a => Tag (repeatCount (xs a)))
      (fun x => lastCopy (xs x) (s x)) (fun x => normalizeRows (xs x)) := by
  refine ⟨(h.len.plus h.edgeCount).cast (fun x => (normal_len (xs x)).symm),?_,?_,
    h.compareRefs inferInstance⟩
  · exact ((h.detail 0).trans first).cast fun z =>
      congrArg Prod.fst (details_ok (s z.1) (xs z.1) z.2 0).symm
  · intro j
    exact ((h.detail j).trans second).cast fun z =>
      congrArg Prod.snd (details_ok (s z.1) (xs z.1) z.2 j).symm

#print axioms normalize

end Named

open Tape

abbrev Unsplit (p q : Program) :=
  let v := fun x => p.generate x
  let w := fun x => q.generate x
  letI := fun x => namesDec (v x).gates (w x).gates
  Named (V:=fun x => Vars (v x).gates (w x).gates)
    (fun _ => none)
    (fun x => inputRows (v x).gates (w x).gates (v x).output (w x).output)

theorem write_unsplit {p q : Program} (h : Unsplit p q) :
    Feed.Writes (Matrix.build p q) ∧ Feed.Writes (Paired.paired p q) := by
  apply write_named
  unfold Unsplit at h
  letI := fun x => namesDec (p.generate x).gates (q.generate x).gates
  letI := fun x => Dense.keyDec (p.generate x).gates (q.generate x).gates
    (p.generate x).output (q.generate x).output
  dsimp only [Normalized,outputRows,outputSign]
  apply Named.normalize
  exact h

#print axioms write_unsplit

end Study003.Stacks.Layout
