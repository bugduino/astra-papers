import LayoutChains

/-! Address a particular variable occurrence without traversing
a dependent table of tags. A copy index is the number of earlier
occurrences of the same symbol, including those in its own row. -/
namespace Study003.Stacks.Layout
open Fast Graph Stream Compiler
variable {T : Type} [DecidableEq T]

theorem update_count (c : T → ℕ) (vs : List T) (v : T) :
    Stream.update c vs v = c v + vs.count v := by
  induction vs generalizing c with
  | nil => simp [Stream.update]
  | cons x xs ih =>
    rw [Stream.update,ih,List.count_cons,Stream.next]
    by_cases h : x = v <;> simp [h]
    omega

theorem number_len (d c : T → ℕ) (xs : List (Emit.Row T)) :
    (number d c xs).length = xs.length := by
  induction xs generalizing c <;> simp [number, *]

theorem number_at (d c : T → ℕ) (xs : List (Emit.Row T)) (i : ℕ) (h : i < xs.length) :
    (number d c xs)[i]? =
      some (tag d (fun v => c v + ((wordsOf xs).take i).flatten.count v) xs[i]) := by
  induction xs generalizing c i with
  | nil => simp at h
  | cons r rs ih =>
    cases i with
    | zero => simp [number]
    | succ i =>
      rw [number,List.getElem?_cons_succ,ih _ i (Nat.lt_of_succ_lt_succ h)]
      simp only [wordsOf,List.map_cons,List.take_succ_cons,List.flatten_cons,List.count_append,
        update_count,add_assoc,List.getElem_cons_succ]

def column (r : Emit.Row T) (j : ℕ) := if j < r.atoms.length then j else 0

omit [DecidableEq T] in
theorem column_le (r : Emit.Row T) (j : ℕ) : column r j ≤ (symbols r).length := by
  have E : r.atoms.length = (symbols r).length := by cases r <;> rfl
  unfold column
  split <;> omega

theorem tag_sign (r : Emit.Row T) (d c : T → ℕ) (j : ℕ) :
    (pick (tag d c r) j).positive = (pick r j).positive := by
  cases r <;> rcases j with _|_|_|j <;> rfl

theorem tag_at (r : Emit.Row T) (d c : T → ℕ) (j : ℕ) :
    (pick (tag d c r) j).var = place d (pick r j).var
      (Stream.update c ((symbols r).take (column r j)) (pick r j).var) := by
  cases r <;> rcases j with _|_|_|j <;> simp [column,Emit.Row.atoms] <;> try rfl

omit [DecidableEq T] in
theorem prefix_eq (xs : List (Emit.Row T)) (i j : ℕ) (h : i < xs.length) :
    (wordsOf xs).flatten.take (startAt (wordsOf xs) i + column xs[i] j) =
      ((wordsOf xs).take i).flatten ++ (symbols xs[i]).take (column xs[i] j) := by
  induction xs generalizing i with
  | nil => simp at h
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [wordsOf,List.map_cons,List.flatten_cons,startAt,List.take_zero,
        List.flatten_nil,List.length_nil,zero_add,List.nil_append,List.getElem_cons_zero]
      exact List.take_append_of_le_length (column_le r j)
    | succ i =>
      specialize ih i (Nat.lt_of_succ_lt_succ h)
      have H : startAt (wordsOf (r::rs)) (i+1) =
          (symbols r).length + startAt (wordsOf rs) i := by simp [startAt,wordsOf]
      rw [H,add_assoc]
      change (symbols r ++ (wordsOf rs).flatten).take _ = _
      rw [List.take_append,List.getElem_cons_succ,ih]
      simp [wordsOf]

abbrev Ref := Place × ℕ
def project {d : T → ℕ} (u : Tag d) : T × ℕ := (u.1,u.2.val)

omit [DecidableEq T] in
theorem project_inj {d : T → ℕ} : Function.Injective (project (d:=d)) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ e
  obtain ⟨h,g⟩ := Prod.mk.inj e
  change x = y at h
  subst y
  change i.val = j.val at g
  rw [Fin.ext g]

def decodeRef (s : T) (xs : List (Emit.Row T)) (r : Ref) :=
  (atName s xs r.1,r.2)

def copyRef (s : T) (xs : List (Emit.Row T)) (i j : ℕ) : Ref :=
  let v := atName s xs (i+1,j)
  let p := startAt (wordsOf xs) i + column (getRow s xs i) j
  ((i+1,j),min (((wordsOf xs).flatten.take p).count v) (repeatCount xs v))

def copiesOf (xs : List (Emit.Row T)) := number (repeatCount xs) (fun _ => 0) xs

theorem copy_ok (s : T) (xs : List (Emit.Row T)) (i j : ℕ) (h : i < xs.length) :
    project (atName (lastCopy xs s) (copiesOf xs) (i+1,j)) =
      decodeRef s xs (copyRef s xs i j) := by
  simp only [atName,getRow,copiesOf,number_at _ _ _ i h,Option.getD_some,
    tag_at,update_count,Nat.zero_add,decodeRef,copyRef,
    List.getElem?_eq_getElem h,prefix_eq xs i j h,List.count_append]
  rfl

end Study003.Stacks.Layout
