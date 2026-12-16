import PairParity

/-! Indexed reads, absent entries and the two polarity records
returned by a copy of the input program. -/
namespace Hazard.Machine
open Cell Build Emit Build.Direct

def optional {A : Type} (e : A → Cell) : Option A → Cell
  | none => nil
  | some a => Cell.pair (e a) nil

variable {I : Type} {t : Task I} {A : I → Type} {n : I → ℕ}
    {xs : ∀ i, List (A i)} {e : ∀ i, A i → Cell} {p : I → ℕ}

theorem Runs.get (h : Runs t (fun i => series (e i) (xs i))) (q : Count t p) :
    Runs t (fun i => optional (e i) ((xs i)[p i]?)) := by
  have v := h.slide q.read q.bound
  apply (Runs.cond v.blank Runs.empty (v.fst.both Runs.empty)).cast
  intro i
  simp only [series,shift,← List.map_drop,decide_eq_true_eq,← List.head?_drop]
  cases (xs i).drop (p i) <;> simp [line,left,optional]

theorem Runs.isSome {y : ∀ i, Option (A i)} (h : Runs t (fun i => optional (e i) (y i))) :
    Runs t (fun i => Cell.flag (y i).isSome) :=
  h.blank.neg.cast fun i => by cases y i <;> simp [optional]

theorem Runs.need {b : I → Bool} (h : Runs t (fun i => Cell.flag (b i))) (v : Bool) :
    Runs t (fun i => Cell.flag (Hazard.need v (b i))) := by
  cases v
  · exact h.neg
  · exact h

theorem Writes.option {y : ∀ i, Option (A i)} {f : ∀ i, Write (n i)}
    (h : Runs t (fun i => optional (e i) (y i)))
    (someCase : ∀ {J : Type} {s : Task J} (a : Access s t) (v : ∀ j, A (a j)),
      (∀ j, y (a j) = some (v j)) → Runs s (fun j => e (a j) (v j)) → Writes s (fun j => f (a j)))
    (noneCase : ∀ {J : Type} {s : Task J} (a : Access s t),
      (∀ j, y (a j) = none) → Writes s (fun j => f (a j))) : Writes t f := by
  apply Writes.branch h.isSome
  · intro J s a u
    let v (j : J) := (y (a j)).get (u j)
    have E (j : J) : y (a j) = some (v j) := (Option.some_get _).symm
    apply someCase a v E
    exact (h.pull a).fst.cast fun j => by rw [E]; rfl
  · intro J s a u
    apply noneCase a
    intro j
    have w := u j
    cases E : y (a j) <;> simp_all only [E,Option.isSome_some,Bool.true_eq_false]

theorem Writes.take {l : I → List Ids} (h : Runs t (fun i => series ids (l i)))
    (u : Count t p) (b : Bool) : Writes (n:=n) t (fun i => takeId (l i) (p i) b) := by
  apply Writes.option (Runs.get (xs:=l) (e:=fun _ => ids) h u)
  · intro J s a v E H
    exact (Writes.use (n:=fun j => n (a j))
      (H.sel (Runs.literal (Cell.flag b)))).cast (fun j => by simp only [takeId,E])
  · intro J s a E
    exact (Writes.constant (n:=fun j => n (a j))
      (Runs.literal (Cell.flag (need b false)))).cast (fun j => by simp only [takeId,E])

#print axioms Writes.take

end Hazard.Machine
