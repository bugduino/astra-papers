import LayoutEmit

/-! To number a symbol, mark unequal names in the deduplicated
directory. Its index is the length of the initial string of ones. -/
namespace Study003.Stacks.Layout
open Fast Graph Stream Stream.Matrix Representation
variable {A : Type} [Size A] [Wire A] {V : A → Type} [∀ a, DecidableEq (V a)]
  {rs : ∀ a, Rows (V a)} {s : ∀ a, V a}

theorem unequal_prefix {T : Type} [DecidableEq T] (x : T) (xs : List T) :
    orderSize (xs.map (fun v => !decide (v = x))) = xs.idxOf x := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : y = x
    · subst y
      simp [orderSize,List.takeWhile]
    · simp [orderSize,List.takeWhile,h, List.idxOf_cons, show x ≠ y from Ne.symm h] at ih ⊢
      exact ih

theorem index_read (short : ∀ a, Short (rs a)) (h : ByRow rs s s) :
    Fast (fun z : A × Place => (ids (rs z.1)).idxOf (value (rs z.1) (s z.1) z.2)) := by
  let t := tokensOf short h
  have P := starts short h.width
  have R := row_fast h.rows P
  have J : Fast (fun z : A × ℕ => addr (rs z.1) z.2) :=
    R.pair (second.minus ((first.pair R).trans P))
  have a : Fast (fun z : (A × Place) × ℕ => z.1.1) := first.trans first
  have i : Fast (fun z : (A × Place) × ℕ => z.1.2) := first.trans second
  have j : Fast (fun z : (A × Place) × ℕ => z.2) := second
  have K := (a.pair j).trans t.mask_fast
  have D := (((a.pair ((a.pair j).trans J)).pair i).trans h.equal).flip
  apply ((compact_fast (first.trans t.count) K D).trans header).cast
  rintro ⟨x,p⟩
  let unequal := fun v => !decide (v = value (rs x) (s x) p)
  rw [← unequal_prefix]
  apply congrArg orderSize
  apply compact_eq _ _ _ unequal (t.mask_ok x)
  intro k
  dsimp only [unequal]
  rw [value_flat]

def book {T : Type} (x : T) (xs : List (Emit.Row T)) := [x] :: xs.map symbols

theorem book_short {T : Type} (x : T) (xs : List (Emit.Row T)) : Short (book x xs) := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl|hr
  · simp
  · obtain ⟨r,_,rfl⟩ := List.mem_map.mp hr
    cases r <;> simp [symbols]

theorem book_ids {T : Type} [DecidableEq T] (x : T) (xs : List (Emit.Row T)) :
    ids (book x xs) = Dense.names x xs := by
  simp [ids,book,Dense.names,List.flatMap_def]

variable {xs : ∀ a, List (Emit.Row (V a))}

theorem book_index (h : ByRow (fun x => book (s x) (xs x)) s s) :
    Fast (fun z : A × Place => (Dense.idx (s z.1) (xs z.1)
      (value (book (s z.1) (xs z.1)) (s z.1) z.2)).val) := by
  have C := fun a => book_short (s a) (xs a)
  have f := index_read C h
  have g := (tokensOf C h).names_fast
  apply ((f.lt (first.trans g)).cond f (const zero)).cast
  rintro ⟨x,p⟩
  simp only [book_ids,Dense.idx,decide_eq_true_eq]
  split <;> rfl

def atName {T : Type} (x : T) (ys : List (Emit.Row T)) : Place → T
  | (0,_) => x
  | (i+1,j) => (pick (getRow x ys i) j).var

def toPlace {T : Type} (x : T) (ys : List (Emit.Row T)) (p : Place) : Place :=
  (p.1,if p.2 < spanAt (book x ys) p.1 then p.2 else 0)

theorem atName_ok {T : Type} (x : T) (ys : List (Emit.Row T)) (p : Place) :
    value (book x ys) x (toPlace x ys p) = atName x ys p := by
  rcases p with ⟨_|i,j⟩
  · simp [value,book,toPlace,atName,spanAt]
  · simp only [value,book,toPlace,atName,spanAt,getRow,List.getElem?_cons_succ,List.getElem?_map]
    cases ys[i]? with
    | none => cases j <;> rfl
    | some r =>
      cases r <;> rcases j with _|_|_|j <;>
        simp [symbols,pick,Emit.Row.atoms] <;> rw [if_neg (by omega)] <;> rfl

theorem name_index (h : ByRow (fun x => book (s x) (xs x)) s s) :
    Fast (fun z : A × Place => (Dense.idx (s z.1) (xs z.1)
      (atName (s z.1) (xs z.1) z.2)).val) := by
  have i : Fast (fun z : A × Place => z.2.1) := second.trans first
  have j : Fast (fun z : A × Place => z.2.2) := second.trans second
  have v := (j.lt ((first.pair i).trans h.width)).cond j (const zero)
  have q : Fast (fun z : A × Place => toPlace (s z.1) (xs z.1) z.2) :=
    (i.pair v).cast fun z => by simp [toPlace]
  apply ((first.pair q).trans (book_index h)).cast
  intro z
  rw [atName_ok]

end Study003.Stacks.Layout
