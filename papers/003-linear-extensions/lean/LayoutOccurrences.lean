import LayoutScan

/-! Address and count occurrences of a source name. Repeated entries
in one row have distinct positions in the flattened sequence. -/
namespace Study003.Stacks.Layout
open Fast Graph Stream
variable {T : Type}

def wordsOf (xs : List (Emit.Row T)) := xs.map symbols

def whereName (xs : List (Emit.Row T)) (i : ℕ) : Place :=
  let p := addr (wordsOf xs) i
  (p.1+1,p.2)

theorem words_flat (xs : List (Emit.Row T)) : (wordsOf xs).flatten = xs.flatMap symbols := by
  simp [wordsOf,List.flatMap_def]

theorem where_ok (s : T) (xs : List (Emit.Row T)) (i : Fin (wordsOf xs).flatten.length) :
    atName s xs (whereName xs i.val) = (wordsOf xs).flatten.get i := by
  obtain ⟨r,j,p,q,e⟩ := coordinates (wordsOf xs) i
  have H : spanAt (book s xs) (r.val+1) = ((wordsOf xs).get r).length := by
    change ((wordsOf xs)[r.val]?.getD []).length = _
    rw [List.getElem?_eq_getElem r.isLt]
    rfl
  have B : j.val < spanAt (book s xs) (r.val+1) := H.symm ▸ j.isLt
  simp only [whereName,addr,p,q]
  rw [← atName_ok,toPlace,if_pos B]
  change value (wordsOf xs) s (r.val,j.val) = _
  rw [← value_flat _ s i]
  simp only [addr,p,q]

variable {A : Type} [Size A] [Wire A] {V : A → Type} [∀ a, DecidableEq (V a)]
  {s : ∀ a, V a} {xs : ∀ a, List (Emit.Row (V a))}

namespace Named
omit [Wire A] in
theorem wordsLen (h : Named s xs) : Fast (fun x => (wordsOf (xs x)).length) :=
  h.len.cast fun _ => (List.length_map _).symm

theorem wordsWidth (h : Named s xs) :
    Fast (fun z : A × ℕ => spanAt (wordsOf (xs z.1)) z.2) :=
  (same.par inc).trans h.width

theorem count (h : Named s xs) : Fast (fun x => (wordsOf (xs x)).flatten.length) :=
  tokenCount h.wordsLen h.wordsWidth

theorem loc (h : Named s xs) : Fast (fun z : A × ℕ => whereName (xs z.1) z.2) :=
  (tokenPlace h.wordsLen h.wordsWidth).trans (inc.par same)

theorem countBefore (h : Named s xs) :
    Fast (fun z : (A × Place) × ℕ =>
      ((wordsOf (xs z.1.1)).flatten.take z.2).count (atName (s z.1.1) (xs z.1.1) z.1.2)) := by
  have a : Fast (fun z : ((A × Place) × ℕ) × ℕ => z.1.1.1) := first.trans (first.trans first)
  have p : Fast (fun z : ((A × Place) × ℕ) × ℕ => z.1.1.2) := first.trans (first.trans second)
  have v := ((a.pair ((a.pair second).trans h.loc)).pair p).trans h.equal
  refine count_fast (ls:=fun z : (A × Place) × ℕ => (wordsOf (xs z.1.1)).flatten)
    (w:=fun z => atName (s z.1.1) (xs z.1.1) z.1.2)
    (first.trans (first.trans h.count)) second v ?_
  intro z i
  dsimp only
  rw [where_ok _ _ i]

theorem copies (h : Named s xs) :
    Fast (fun z : A × Place => repeatCount (xs z.1) (atName (s z.1) (xs z.1) z.2)) := by
  apply (((same.pair (first.trans h.count)).trans h.countBefore).trans dec).cast
  intro z
  dsimp only
  rw [List.take_length,words_flat]
  rfl
end Named

end Study003.Stacks.Layout
