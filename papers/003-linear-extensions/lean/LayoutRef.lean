import LayoutNumber

/-! A reference to a normalized name consists of an original position
and a copy number. The distinguished variable uses its last copy. -/
namespace Study003.Stacks.Layout
open Fast Graph Stream Compiler
variable {T : Type} [DecidableEq T]

def chainRows (xs : List (Emit.Row T)) := (byLast xs).flatten.map Stream.chain

theorem normal_eq (xs : List (Emit.Row T)) :
    normalizeRows xs = copiesOf xs ++ chainRows xs := by
  simp only [normalizeRows,copiesOf,chainRows,byLast,pieces_flat,words_flat]

def edgeRef (xs : List (Emit.Row T)) (i j : ℕ) : Ref :=
  let v := addr (byLast xs) i
  (whereName xs v.1, if j = 1 then v.2+1 else v.2)

omit [DecidableEq T] in
theorem chain_entry {d : T → ℕ} (e : Edge d) (j : ℕ) :
    project (pick (Stream.chain e) j).var = (e.1,if j = 1 then e.2.val+1 else e.2.val) := by
  rcases j with _|_|j <;> rfl

theorem edge_ok (s : T) (xs : List (Emit.Row T)) (i j : ℕ)
    (h : i < (byLast xs).flatten.length) :
    project (atName (lastCopy xs s) (chainRows xs) (i+1,j)) =
      decodeRef s xs (edgeRef xs i j) := by
  simp only [atName,getRow,chainRows,List.getElem?_map,List.getElem?_eq_getElem h]
  change project (pick (Stream.chain ((byLast xs).flatten.get ⟨i,h⟩)) j).var = _
  rw [chain_entry]
  obtain ⟨q,e,f,g⟩ := piece_value (repeatCount xs) (wordsOf xs).flatten ⟨i,h⟩
  change rowFor (byLast xs) i = q.val at e
  change ((byLast xs).flatten.get ⟨i,h⟩).1 = _ at f
  change ((byLast xs).flatten.get ⟨i,h⟩).2.val = colFor (byLast xs) i at g
  simp only [decodeRef,edgeRef,addr,e,where_ok s xs q,f,g]

def signRef (s : T) (xs : List (Emit.Row T)) : Ref := ((0,0),repeatCount xs s)

def namedRef (s : T) (xs : List (Emit.Row T)) (p : Place) : Ref :=
  let i := p.1-1
  let k := i-xs.length
  if p.1 = 0 then signRef s xs
  else if i < xs.length then copyRef s xs i p.2
  else if k < (byLast xs).flatten.length then edgeRef xs k p.2
  else signRef s xs

theorem copies_len (xs : List (Emit.Row T)) : (copiesOf xs).length = xs.length :=
  number_len ..

theorem ref_ok (s : T) (xs : List (Emit.Row T)) (p : Place) :
    project (atName (lastCopy xs s) (normalizeRows xs) p) =
      decodeRef s xs (namedRef s xs p) := by
  rcases p with ⟨_|i,j⟩
  · rfl
  simp only [namedRef,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,normal_eq]
  by_cases h : i < xs.length
  · have L := h.trans_le (copies_len xs).ge
    rw [if_pos h,← copy_ok s xs i j h]
    simp only [atName,getRow,List.getElem?_append_left L]
  · have L : (copiesOf xs).length ≤ i := (copies_len xs).le.trans (le_of_not_gt h)
    rw [if_neg h]
    by_cases q : i-xs.length < (byLast xs).flatten.length
    · rw [if_pos q,← edge_ok s xs (i-xs.length) j q]
      simp only [atName,getRow,List.getElem?_append_right L,copies_len]
    · have R : (chainRows xs).length ≤ i-xs.length := by
        rw [chainRows,List.length_map]
        exact le_of_not_gt q
      simp only [if_neg q,atName,getRow,List.getElem?_append_right L,copies_len,
        List.getElem?_eq_none R,Option.getD_none]
      cases j <;> rfl

theorem normal_len (xs : List (Emit.Row T)) :
    (normalizeRows xs).length = xs.length + (byLast xs).flatten.length := by
  rw [normal_eq,List.length_append,copies_len,chainRows,List.length_map]

def details (s : T) (xs : List (Emit.Row T)) (i j : ℕ) : ℕ × Bool :=
  if i < xs.length then
    ((getRow s xs i).atoms.length,(pick (getRow s xs i) j).positive)
  else if i-xs.length < (byLast xs).flatten.length then (2,decide (j ≠ 1))
  else (1,true)

theorem details_ok (s : T) (xs : List (Emit.Row T)) (i j : ℕ) :
    let r := getRow (lastCopy xs s) (normalizeRows xs) i
    (r.atoms.length,(pick r j).positive) = details s xs i j := by
  rw [normal_eq]
  by_cases h : i < xs.length
  · have L := h.trans_le (copies_len xs).ge
    simp only [getRow,List.getElem?_append_left L]
    simp only [getRow,copiesOf,number_at _ _ _ i h,
      Option.getD_some,tag_sign,details,if_pos h,List.getElem?_eq_getElem h]
    cases xs[i] <;> rfl
  · have L : (copiesOf xs).length ≤ i := (copies_len xs).le.trans (le_of_not_gt h)
    simp only [getRow,List.getElem?_append_right L,copies_len,details,if_neg h,
      chainRows,List.getElem?_map]
    by_cases q : i-xs.length < (byLast xs).flatten.length
    · rw [if_pos q,List.getElem?_eq_getElem q]
      rcases j with _|_|j <;> rfl
    · rw [if_neg q,List.getElem?_eq_none (le_of_not_gt q)]
      cases j <;> rfl

end Study003.Stacks.Layout
