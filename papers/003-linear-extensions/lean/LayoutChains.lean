import LayoutOccurrences

/-! Edges linking copies of a name occur in a block at its last
occurrence. All earlier occurrences contribute an empty block. -/
namespace Study003.Stacks.Layout
open Fast Graph Stream Compiler
variable {T : Type} [DecidableEq T]

def pieces (d : T → ℕ) : List T → Rows (Edge d)
  | [] => []
  | v :: vs => (if v ∈ vs then [] else slice d v) :: pieces d vs

theorem pieces_flat (d : T → ℕ) (vs : List T) :
    (pieces d vs).flatten = edges d vs.dedup := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [pieces,List.flatten_cons,ih]
    by_cases h : v ∈ vs
    · rw [if_pos h,List.dedup_cons_of_mem h,List.nil_append]
    · rw [if_neg h,List.dedup_cons_of_not_mem h]
      rfl

theorem pieces_len (d : T → ℕ) (vs : List T) : (pieces d vs).length = vs.length := by
  induction vs <;> simp [pieces, *]

theorem piece_at (d : T → ℕ) (vs : List T) (i : Fin vs.length) :
    (pieces d vs)[i.val]? =
      some (if vs.get i ∈ vs.drop (i.val+1) then [] else slice d (vs.get i)) := by
  induction vs with
  | nil => exact Fin.elim0 i
  | cons v vs ih =>
    rcases i with ⟨_|i,h⟩
    · rfl
    · exact ih ⟨i,Nat.lt_of_succ_lt_succ h⟩

theorem piece_value (d : T → ℕ) (vs : List T) (i : Fin (pieces d vs).flatten.length) :
    ∃ j : Fin vs.length,
      rowFor (pieces d vs) i.val = j.val ∧
      ((pieces d vs).flatten.get i).1 = vs.get j ∧
      ((pieces d vs).flatten.get i).2.val = colFor (pieces d vs) i.val := by
  obtain ⟨r,u,h,k,e⟩ := coordinates (pieces d vs) i
  let j : Fin vs.length := ⟨r.val,r.isLt.trans_le (pieces_len d vs).le⟩
  have P := piece_at d vs j
  have Q : (pieces d vs)[j.val]? = some ((pieces d vs).get r) :=
    List.getElem?_eq_getElem r.isLt
  rw [Q,Option.some.injEq] at P
  have B : ((pieces d vs).get r)[u.val]? = some ((pieces d vs).flatten.get i) := by
    rw [List.getElem?_eq_getElem u.isLt,e]
    rfl
  replace B := (congrArg (fun v => v[u.val]?) P).symm.trans B
  split at B
  · simp at B
  · rw [slice,List.getElem?_map] at B
    cases L : (List.finRange (d (vs.get j)))[u.val]? with
    | none => rw [L] at B; contradiction
    | some t =>
      rw [L] at B
      change some (⟨vs.get j,t⟩ : Edge d) = some _ at B
      replace B := Option.some.inj B
      have R := List.getElem?_eq_some_iff.mp L
      obtain ⟨hu,he⟩ := R
      have V : t.val = u.val := by rw [← he]; simp
      refine ⟨j,h,congrArg Sigma.fst B.symm,?_⟩
      rw [← B,k]
      exact V

def byLast (xs : List (Emit.Row T)) :=
  pieces (repeatCount xs) (wordsOf xs).flatten

def equalToken (s : T) (xs : List (Emit.Row T)) (i j : ℕ) :=
  decide (atName s xs (whereName xs i) = atName s xs (whereName xs j))

theorem piece_span (s : T) (xs : List (Emit.Row T)) (i : ℕ) :
    spanAt (byLast xs) i =
      if decide (i < (wordsOf xs).flatten.length) &&
          lastAt (wordsOf xs).flatten.length (equalToken s xs) i then
        repeatCount xs (atName s xs (whereName xs i)) else 0 := by
  let v := (wordsOf xs).flatten
  by_cases h : i < v.length
  · let j : Fin v.length := ⟨i,h⟩
    have H := lastAt_eq v (equalToken s xs)
      (fun a b => by rw [equalToken,where_ok _ _ a,where_ok _ _ b]) j
    change ((pieces (repeatCount xs) v)[j.val]?.getD []).length =
      if decide (j.val < v.length) && lastAt v.length (equalToken s xs) j.val then
        repeatCount xs (atName s xs (whereName xs j.val)) else 0
    rw [piece_at _ v j,where_ok s xs j]
    simp only [Bool.and_eq_true,decide_eq_true_eq,j.isLt,true_and,H]
    by_cases q : v.get j ∈ v.drop (j.val+1)
    · rw [if_pos q,if_neg (not_not.mpr q)]
      rfl
    · rw [if_neg q,if_pos q]
      simp [slice,v]
  · have L : (byLast xs).length ≤ i := (pieces_len _ v).le.trans (le_of_not_gt h)
    simp only [Bool.and_eq_true,decide_eq_true_eq,spanAt,List.getElem?_eq_none L]
    rw [if_neg (fun e => h e.1)]
    rfl

variable {A : Type} [Size A] [Wire A] {V : A → Type} [∀ a, DecidableEq (V a)]
  {s : ∀ a, V a} {xs : ∀ a, List (Emit.Row (V a))}

namespace Named
theorem pieceWidth (h : Named s xs) :
    Fast (fun z : A × ℕ => spanAt (byLast (xs z.1)) z.2) := by
  have a : Fast (fun z : (A × ℕ) × ℕ => z.1.1) := first.trans first
  have e : Fast (fun z : (A × ℕ) × ℕ => equalToken (s z.1.1) (xs z.1.1) z.1.2 z.2) :=
    ((a.pair (first.trans h.loc)).pair ((a.pair second).trans h.loc)).trans h.equal
  have u := last_fast (eq:=fun x => equalToken (s x) (xs x)) h.count e
  have b := (second.lt (first.trans h.count)).both u
  exact (b.cond ((first.pair h.loc).trans h.copies) (const zero)).cast
    (fun z => (piece_span (s z.1) (xs z.1) z.2).symm)

theorem pieceLen (h : Named s xs) :
    Fast (fun x => (byLast (xs x)).length) :=
  h.count.cast fun _ => (pieces_len _ _).symm

theorem edgeCount (h : Named s xs) :
    Fast (fun x => (byLast (xs x)).flatten.length) :=
  tokenCount h.pieceLen h.pieceWidth

theorem edgePlace (h : Named s xs) :
    Fast (fun z : A × ℕ => addr (byLast (xs z.1)) z.2) :=
  tokenPlace h.pieceLen h.pieceWidth
end Named

end Study003.Stacks.Layout
