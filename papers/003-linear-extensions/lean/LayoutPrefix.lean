import LayoutExpand

/-! Bounded increments give random access to the two offsets of
a source row. Each offset is a sum over the preceding rows only. -/
namespace Study003.Stacks.Layout
open Fast Graph Emit
variable {V : Type}

def prefixCost (f : V → ℕ) (xs : List V) (i : ℕ) :=
  ((xs.take i).map f).sum

theorem prefix_succ (f : V → ℕ) (r : V) (xs : List V) (i : ℕ) :
    prefixCost f (r :: xs) (i+1) = f r + prefixCost f xs i := by
  simp [prefixCost]

theorem prefix_rep (f : V → ℕ) (xs : List V) (i : ℕ) :
    startAt (xs.map (fun v => List.replicate (f v) ())) i = prefixCost f xs i := by
  induction xs generalizing i with
  | nil => simp [startAt,prefixCost]
  | cons r rs ih =>
    cases i with
    | zero => simp [startAt,prefixCost]
    | succ i =>
      rw [prefix_succ,← ih i]
      simp [startAt]

variable {A : Type} [Size A] [Wire A] {W : A → Type}
  {xs : ∀ a, List (W a)} {w : ∀ a, W a} {f : ∀ a, W a → ℕ}

theorem prefix_fast (c : ℕ) (b : ∀ a r, f a r ≤ c)
    (len : Fast (fun x => (xs x).length))
    (h : Fast (fun z : A × ℕ => f z.1 ((xs z.1)[z.2]?.getD (w z.1)))) :
    Fast (fun z : A × ℕ => prefixCost (f z.1) (xs z.1) z.2) := by
  let vs := fun a => (xs a).map (fun r => List.replicate (f a r) ())
  have lim : ∀ a, ∀ v ∈ vs a, v.length ≤ c := by
    intro a v hv
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hv
    simpa using b a r
  have H : Fast (fun z : A × ℕ => spanAt (vs z.1) z.2) := by
    apply ((second.lt (first.trans len)).cond h (const zero)).cast
    rintro ⟨a,i⟩
    by_cases he : i < (xs a).length
    · simp [vs,spanAt,he,List.getElem?_map,List.getElem?_eq_getElem he]
    · simp [vs,spanAt,he,List.getElem?_map,List.getElem?_eq_none (le_of_not_gt he)]
  exact (batch_starts c lim H).cast fun _ => prefix_rep ..

variable {ι : Type}
open Emit.Stream (Phase chunk)

theorem part_app (b : Phase) (p : ℕ) (ts us : List (Ticket ι)) :
    runPart b p (ts ++ us) =
      runPart b p ts ++ runPart b (p + (ts.map Ticket.steps).sum) us := by
  induction ts generalizing p with
  | nil => simp [runPart]
  | cons t ts ih =>
    simp only [List.cons_append,runPart,ih,List.append_assoc,List.map_cons,List.sum_cons,
      Nat.add_assoc]

theorem run_bound (b : Phase) (p : ℕ) (ts : List (Ticket ι)) :
    (runPart b p ts).length ≤ 18 * ts.length := by
  induction ts generalizing p with
  | nil => simp [runPart]
  | cons t ts ih =>
    rw [runPart,List.length_append,List.length_cons]
    have := ih (p+t.steps)
    have := (Emit.Stream.chunk_bound b p t).1
    omega

theorem run_path (s : ι) (p : ℕ) (ts : List (Ticket ι)) :
    pathPart s p ts = runPart .links p ts ++ Emit.Stream.last s (p + (ts.map Ticket.steps).sum) := by
  induction ts generalizing p with
  | nil => simp [pathPart,runPart,Emit.Stream.last]
  | cons t ts ih =>
    simp only [pathPart,ih,runPart,chunk,List.append_assoc,List.map_cons,List.sum_cons,Nat.add_assoc]

theorem run_lits (p : ℕ) (ts : List (Ticket ι)) :
    ts.flatMap Ticket.literalRows = runPart .literals p ts := by
  induction ts generalizing p with
  | nil => rfl
  | cons t ts ih =>
    rw [List.flatMap_cons,runPart,ih (p+t.steps)]
    rfl

end Study003.Stacks.Layout
