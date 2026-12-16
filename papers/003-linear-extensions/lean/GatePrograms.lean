import GateCells

/-! From gate records to both binary outputs. Use the same input
and output indices as the typed circuit compiler. -/
namespace Study003.Stacks.Layout.Gate
open Fast Stream Tape
variable {A : Type} [Size A] [Wire A] {V : A → Type} [∀ a, DecidableEq (V a)]
  {s : ∀ a, V a} {xs : ∀ a, List (Emit.Row (V a))} {f : ∀ a, V a → Key}

theorem key_eq {p q : A → Key} (h : Fast p) (j : Fast q) :
    Fast (fun x => decide (p x = q x)) := by
  have a := h.trans second
  have b := j.trans second
  have c := a.trans second
  have d := b.trans second
  apply (((h.trans first).eq (j.trans first)).both
    (((a.trans first).eq (b.trans first)).both
    (((c.trans first).eq (d.trans first)).both ((c.trans second).eq (d.trans second))))).cast
  intro x
  apply Bool.eq_iff_iff.mpr
  simp [Prod.ext_iff]

variable (h : Lines (fun a => (xs a).map (Dense.row (f a))))
  (hs : ∀ a, f a (s a) = control)
include h hs

omit [Wire A] [∀ a, DecidableEq (V a)] in
theorem fields (k : ℕ) :
    Fast (fun z : A × ℕ => view k (Dense.row (f z.1) (getRow (s z.1) (xs z.1) z.2))) := by
  apply (h k).get.cast
  rintro ⟨a,i⟩
  rw [← read_row,hs]
  rfl

omit [∀ a, DecidableEq (V a)] in
theorem name_read :
    Fast (fun z : A × Place => f z.1 (atName (s z.1) (xs z.1) z.2)) := by
  have i : Fast (fun z : A × Place => z.2.1) := second.trans first
  have k : Fast (fun z : A × Place => z.2.2) := second.trans second
  have H (j : ℕ) : Fast (fun z : A × Place =>
      f z.1 (pick (getRow (s z.1) (xs z.1) (z.2.1-1)) j).var) := by
    apply ((((first.pair (i.trans dec)).trans (fields h hs j)).trans second).trans first).cast
    rintro ⟨a,u,v⟩
    dsimp only [view]
    cases getRow (s a) (xs a) (u-1) <;> rcases j with _|_|_|j <;> rfl
  apply ((i.trans empty).cond (const initKey)
    ((k.eq (const (lit 1))).cond (H 1) ((k.eq (const (lit 2))).cond (H 2) (H 0)))).cast
  rintro ⟨a,(_|i),j⟩
  · simp [atName,hs]
  · rcases j with _|_|_|j
    · rfl
    · rfl
    · rfl
    · change f a (pick (getRow (s a) (xs a) i) 0).var =
        f a (pick (getRow (s a) (xs a) i) (j+3)).var
      cases getRow (s a) (xs a) i <;> rfl

theorem named (inj : ∀ a, Function.Injective (f a)) : Named s xs := by
  refine ⟨(h 0).len.cast (fun _ => List.length_map _),?_,?_,?_⟩
  · apply ((fields h hs 0).trans first).cast
    rintro ⟨a,i⟩
    dsimp only [view]
    cases getRow (s a) (xs a) i <;> rfl
  · intro j
    apply (((fields h hs j).trans second).trans second).cast
    rintro ⟨a,i⟩
    dsimp only [view]
    cases getRow (s a) (xs a) i <;> rcases j with _|_|_|j <;> rfl
  · have H := name_read h hs
    have I : Fast (fun z : (A × Place) × Place => z.1.1) := first.trans first
    apply (key_eq (first.trans H) ((I.pair second).trans H)).cast
    intro z
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,(inj _).eq_iff]

omit h hs in
theorem evaluate (e : Expr) : Fast (fun x : Bits => e.eval x.length) := by
  induction e with
  | num c => exact const (lit c)
  | input => exact len
  | add _ _ h g => exact h.plus g
  | mul _ _ h g => exact h.times g

structure Access (p : Program) : Prop where
  gates : Codes (fun x => ops (p.generate x).gates)
  output : Fast (fun x => (p.generate x).output.val)

omit h hs in
theorem write {p q : Program} (hp : Access p) (hq : Access q) :
    Feed.Writes (Matrix.build p q) ∧ Feed.Writes (Paired.paired p q) := by
  apply write_unsplit
  unfold Unsplit
  letI := fun x => namesDec (p.generate x).gates (q.generate x).gates
  apply named (f:=fun x => name (p.generate x).gates (q.generate x).gates) _ (fun _ => rfl)
    (fun _ => name_inj _ _)
  intro k
  exact (((side 1 false hp.gates (evaluate p.width) hp.output k).append
    (side 2 true hq.gates (evaluate q.width) hq.output k))).cast fun _ => (rows_eq ..).symm

#print axioms write

end Study003.Stacks.Layout.Gate
