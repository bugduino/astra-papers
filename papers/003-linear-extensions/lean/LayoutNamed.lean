import LayoutIndex

/-! No numerical rank is supplied with a variable. Equality on names,
the signs and the row arities suffice to compute the dense index. -/
namespace Study003.Stacks.Layout
open Fast Graph Stream
variable {A : Type} [Size A] [Wire A] {V : A → Type} [∀ a, DecidableEq (V a)]
  {s : ∀ a, V a} {xs : ∀ a, List (Emit.Row (V a))}

structure Named (s : ∀ a, V a) (xs : ∀ a, List (Emit.Row (V a))) : Prop where
  len : Fast (fun x => (xs x).length)
  arity : Fast (fun z : A × ℕ => (getRow (s z.1) (xs z.1) z.2).atoms.length)
  sign : ∀ i : ℕ, Fast (fun z : A × ℕ => (pick (getRow (s z.1) (xs z.1) z.2) i).positive)
  equal : Fast (fun z : (A × Place) × Place =>
    decide (atName (s z.1.1) (xs z.1.1) z.1.2 = atName (s z.1.1) (xs z.1.1) z.2))

theorem Named.width (h : Named s xs) :
    Fast (fun z : A × ℕ => spanAt (book (s z.1) (xs z.1)) z.2) := by
  have i : Fast (fun z : A × ℕ => z.2-1) := second.trans dec
  apply ((second.trans empty).cond (const (lit 1))
    ((i.lt (first.trans h.len)).cond ((first.pair i).trans h.arity) (const zero))).cast
  rintro ⟨x,_|i⟩
  · rfl
  · by_cases hi : i < (xs x).length
    · simp [spanAt,book,hi,getRow,List.getElem?_map,List.getElem?_eq_getElem hi]
      cases (xs x)[i] <;> rfl
    · simp [spanAt,book,hi,List.getElem?_map,List.getElem?_eq_none (le_of_not_gt hi)]

def safe {T : Type} (x : T) (ys : List (Emit.Row T)) (p : Place) : Place :=
  if p.2 < spanAt (book x ys) p.1 then p else (0,0)

theorem safe_ok {T : Type} (x : T) (ys : List (Emit.Row T)) (p : Place) :
    atName x ys (safe x ys p) = value (book x ys) x p := by
  unfold safe
  split
  next h => rw [← atName_ok,toPlace,if_pos h]
  next h =>
    simp [value,atName,List.getElem?_eq_none (le_of_not_gt (show ¬ p.2 <
      ((book x ys)[p.1]?.getD []).length from h))]

theorem Named.byRow (h : Named s xs) :
    ByRow (fun x => book (s x) (xs x)) s s := by
  have S : Fast (fun z : A × Place => safe (s z.1) (xs z.1) z.2) := by
    have i : Fast (fun z : A × Place => z.2.1) := second.trans first
    have j : Fast (fun z : A × Place => z.2.2) := second.trans second
    exact ((j.lt ((first.pair i).trans h.width)).cond second
      ((const zero).pair (const zero))).cast fun z => by simp [safe]
  have F := (((first.pair S).pair ((const zero).pair (const zero))).trans h.equal)
  have E : Fast (fun z : A × Place => decide (value (book (s z.1) (xs z.1)) (s z.1) z.2 =
      s z.1)) := F.cast fun z => by dsimp only; rw [safe_ok]; rfl
  refine ⟨(h.len.trans inc).cast (fun _ => by simp [book]),h.width,?_,E,E⟩
  have c : Fast (fun z : (A × Place) × Place => z.1.1) := first.trans first
  apply (((c.pair (first.trans S)).pair ((c.pair second).trans S)).trans h.equal).cast
  intro z
  dsimp only
  rw [safe_ok,safe_ok]

variable {T U : Type}

theorem read_row (f : T → U) (x : T) (ys : List (Emit.Row T)) (i : ℕ) :
    getRow (f x) (ys.map (Dense.row f)) i = Dense.row f (getRow x ys i) := by
  simp only [getRow,List.getElem?_map]
  cases ys[i]? <;> rfl

theorem read_atom (f : T → U) (x : T) (ys : List (Emit.Row T)) (i j : ℕ) :
    pick (getRow (f x) (ys.map (Dense.row f)) i) j =
      Dense.move f (pick (getRow x ys i) j) := by
  rw [read_row]
  cases getRow x ys i <;> rcases j with _|_|_|j <;> rfl

theorem Named.source (h : Named s xs) :
    Source (n:=fun x => (Dense.names (s x) (xs x)).length)
      (fun x => Dense.idx (s x) (xs x) (s x))
      (fun x => (xs x).map (Dense.row (Dense.idx (s x) (xs x)))) := by
  have I := name_index h.byRow
  refine ⟨(same.pair ((const zero).pair (const zero))).trans I,
    h.len.cast (fun _ => (List.length_map _).symm),⟨?_,?_⟩⟩
  · apply h.arity.cast
    rintro ⟨a,i⟩
    rw [read_row]
    cases getRow (s a) (xs a) i <;> rfl
  · intro j
    have P := (first.pair ((second.trans inc).pair (const (lit j)))).trans I
    constructor
    · apply P.cast
      rintro ⟨x,i⟩
      change _ = (pick (ι:=Fin (Dense.names (s x) (xs x)).length) _ j).var.val
      rw [read_atom]
      rfl
    · apply (h.sign j).cast
      rintro ⟨x,i⟩
      change _ = (pick _ j).positive
      rw [read_atom]
      rfl

theorem Named.output (h : Named s xs) :
    Addresses (fun x => Dense.dense (s x) (xs x)) := h.source.addresses

#print axioms Named.output

open Tape
abbrev Normalized (p q : Program) :=
  let v := fun x => p.generate x
  let w := fun x => q.generate x
  letI := fun x => Dense.keyDec (v x).gates (w x).gates (v x).output (w x).output
  Named (V:=fun x => Keys (v x).gates (w x).gates (v x).output (w x).output)
    (fun x => outputSign (v x).gates (w x).gates (v x).output (w x).output)
    (fun x => outputRows (v x).gates (w x).gates (v x).output (w x).output)

theorem write_named {p q : Program} (h : Normalized p q) :
    Feed.Writes (Matrix.build p q) ∧ Feed.Writes (Paired.paired p q) :=
by
  apply write_numbered
  unfold Normalized at h
  letI := fun x => Dense.keyDec (p.generate x).gates (q.generate x).gates
    (p.generate x).output (q.generate x).output
  have H := h.source
  dsimp only [outputRows,outputSign] at H
  dsimp only [Numbered,Dense.instanceOf,Dense.reduce,Dense.index]
  exact H

#print axioms write_named

end Study003.Stacks.Layout
