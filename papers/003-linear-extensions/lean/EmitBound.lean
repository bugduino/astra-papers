import Stream

/-!
Cost model. The first stage uses a fixed program, input-name references,
unary counters with constant increments, immutable list tails and emission
of at most one tagged word per transition. The size of every template
introduced by one dispatch is bounded independently of the input.
-/
namespace Study003.Emit.Stream
open Study003.Graph (Short short_links short_six links)
variable {ι : Type}

theorem expand_bound (j a : ℕ) (x : Row ι) :
    (x.expand j a).length ≤ 7 ∧ x.used ≤ 4 := by
  cases x <;> simp [Row.expand, Row.used]

theorem plan_bound (j a : ℕ) (xs : List (Row ι)) :
    (plan j a xs).length ≤ 7 * xs.length := by
  induction xs generalizing j a with
  | nil => simp [plan]
  | cons x xs ih =>
    rw [plan,List.length_append,List.length_cons]
    have h := ih (j+1) (a+x.used)
    have e := (expand_bound j a x).1
    omega

theorem chunk_bound (d : Phase) (p : ℕ) (t : Ticket ι) :
    (chunk d p t).length ≤ 18 ∧ Short (chunk d p t) := by
  cases d with
  | links =>
    cases t with
    | entry j i =>
      refine ⟨by change 12 ≤ 18; decide,?_⟩
      exact (short_links _ _ _ _).append (short_links _ _ _ _)
    | clause j a xs =>
      refine ⟨by change 16 ≤ 18; decide,?_⟩
      exact ((short_links _ _ _ _).append (short_links _ _ _ _)).append (short_links _ _ _ _)
  | literals =>
    cases t with
    | entry => exact ⟨by change 0 ≤ 18; decide,by simp [chunk,Ticket.literalRows,Short]⟩
    | clause j a xs =>
      constructor
      · cases xs <;> simp [chunk,Ticket.literalRows,Row.atoms,Study003.Graph.sixRows]
      · intro row hr
        obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp hr
        exact short_six (slot (.aux a)) (input x.var) x.positive (.cut j,false)
          (.cut j,true) row hx

theorem write_bound {α : Type} {rs : Study003.Graph.Rows α} (hs : Short rs) :
    writeCost rs ≤ 1 + 6 * rs.length := by
  unfold writeCost
  induction rs with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨hr,ht⟩ := List.forall_mem_cons.mp hs
    rw [List.flatten_cons,List.length_append,List.length_cons]
    have h := ih ht
    omega

theorem work_bound (d : Phase) (p : ℕ) (ts : List (Ticket ι)) :
    cost d p ts ≤ 110 * ts.length := by
  induction ts generalizing p with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨hl,hs⟩ := chunk_bound d p t
    have hc := write_bound hs
    have hr := ih (advance d p t)
    rw [cost,List.length_cons]
    omega

/-- Building the clock requires one pass over the input, increasing a
unary counter by a fixed constant for each input row. -/
def budget : List (Row ι) → ℕ
  | [] => 35
  | _ :: xs => budget xs + 1544

theorem budget_eq (xs : List (Row ι)) : budget xs = 35 + 1544 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [budget,ih,List.length_cons]; omega

theorem cycles_le (s : ι) (xs : List (Row ι)) : cycles s xs ≤ budget xs := by
  let ts := plan 0 0 xs
  let p := cursor .links 0 ts
  have hn : ts.length ≤ 7 * xs.length := plan_bound ..
  have h₁ := work_bound .links 0 ts
  have h₂ := work_bound .literals (p+1) ts
  have h₃ : writeCost (first (ι := ι)) = 4 := rfl
  have h₄ : writeCost (last s p) = 21 := rfl
  have h₅ : writeCost (ends (ι := ι) (p+1)) = 7 := rfl
  rw [budget_eq]
  change 1 + writeCost (first (ι := ι)) + (2 * xs.length + cost .links 0 ts + 1) +
    writeCost (last s p) + (2 * xs.length + cost .literals (p+1) ts + 1) +
    writeCost (ends (ι := ι) (p+1)) ≤ _
  omega

theorem stopped (s : ι) (xs : List (Row ι)) (n : ℕ) : Runs s xs n .stop .stop [] := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih.silent rfl

/-- The executable transducer uses the input-length clock. -/
def output (s : ι) (xs : List (Row ι)) : List (Token ι) :=
  (drive s xs (budget xs) .start).1

theorem bounded_run (s : ι) (xs : List (Row ι)) :
    drive s xs (35 + 1544 * xs.length) .start = (render (emit s xs), .stop) := by
  have he := (exact_run s xs).join (stopped s xs (budget xs - cycles s xs))
  rw [Nat.add_sub_of_le (cycles_le s xs),List.append_nil,budget_eq] at he
  exact he

theorem output_eq (s : ι) (xs : List (Row ι)) : output s xs = render (emit s xs) := by
  rw [output,budget_eq,bounded_run]

theorem serialized (bs : List (Study003.Link.Block ι)) (s : ι) :
    output s (bs.map erase) =
      render ⟨wire bs (Study003.Graph.Alloc.Z bs false),
        wire bs (Study003.Graph.Alloc.Z bs true),
        rename (wire bs) (Study003.Graph.Alloc.graph bs s)⟩ := by
  rw [output_eq,emit_exact]

#print axioms Study003.Emit.Stream.chunk_bound
#print axioms Study003.Emit.Stream.bounded_run
#print axioms Study003.Emit.Stream.serialized

end Study003.Emit.Stream
