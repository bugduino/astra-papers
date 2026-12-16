import PairChoices

/-! Boolean operations and bounded quantification over encoded lists. -/
namespace Hazard.Machine
open Cell

variable {I : Type} {t : Task I} {A : I → Type}
    {xs : ∀ i, List (A i)} {e : ∀ i, A i → Cell} {p q : I → Bool}

theorem Runs.and (h : Runs t (fun i => Cell.flag (p i))) (k : Runs t (fun i => Cell.flag (q i))) :
    Runs t (fun i => Cell.flag (p i && q i)) :=
  (Runs.cond h k Runs.empty).cast fun i => by cases p i <;> rfl

theorem Runs.or (h : Runs t (fun i => Cell.flag (p i))) (k : Runs t (fun i => Cell.flag (q i))) :
    Runs t (fun i => Cell.flag (p i || q i)) :=
  (Runs.cond h (Runs.literal (Cell.flag true)) k).cast fun i => by cases p i <;> rfl

theorem Runs.iff (h : Runs t (fun i => Cell.flag (p i))) (k : Runs t (fun i => Cell.flag (q i))) :
    Runs t (fun i => Cell.flag (decide (p i = q i))) :=
  (Runs.cond h k k.neg).cast fun i => by cases p i <;> cases q i <;> rfl

theorem Runs.all (p : ∀ i, A i → Bool) (h : Runs t (fun i => series (e i) (xs i)))
    (len : Fits t (fun i => (xs i).length))
    (each : ∀ {J : Type} {s : Task J} (a : Access s t) (x : ∀ j, A (a j)),
      (∀ j, x j ∈ xs (a j)) → Runs s (fun j => e (a j) (x j)) →
      Runs s (fun j => Cell.flag (p (a j) (x j)))) :
    Runs t (fun i => Cell.flag ((xs i).all (p i))) := by
  apply Runs.back (fun i l => Cell.flag (l.all (p i))) h len (Runs.literal (Cell.flag true))
  intro J s a x _ hx u v
  exact ((each a x (fun j => (hx j).subset (by simp)) u).and v).cast fun _ => by
    rw [List.all_cons]

theorem Runs.select (p : ∀ i, A i → Bool) (h : Runs t (fun i => series (e i) (xs i)))
    (len : Fits t (fun i => (xs i).length))
    (each : ∀ {J : Type} {s : Task J} (a : Access s t) (x : ∀ j, A (a j)),
      (∀ j, x j ∈ xs (a j)) → Runs s (fun j => e (a j) (x j)) →
      Runs s (fun j => Cell.flag (p (a j) (x j)))) :
    Runs t (fun i => series (e i) ((xs i).filter (p i))) := by
  apply Runs.back (fun i l => series (e i) (l.filter (p i))) h len Runs.empty
  intro J s a x _ hx u v
  have z := each a x (fun j => (hx j).subset (by simp)) u
  apply (Runs.cond z (u.both v) v).cast
  intro j
  simp only [List.filter_cons]
  split <;> rfl

theorem Runs.find (p : ∀ i, A i → Bool) (h : Runs t (fun i => series (e i) (xs i)))
    (len : Fits t (fun i => (xs i).length))
    (each : ∀ {J : Type} {s : Task J} (a : Access s t) (x : ∀ j, A (a j)),
      (∀ j, x j ∈ xs (a j)) → Runs s (fun j => e (a j) (x j)) →
      Runs s (fun j => Cell.flag (p (a j) (x j)))) :
    Runs t (fun i => optional (e i) ((xs i).find? (p i))) := by
  apply Runs.back (fun i l => optional (e i) (l.find? (p i))) h len Runs.empty
  intro J s a x _ hx u v
  have z := each a x (fun j => (hx j).subset (by simp)) u
  apply (Runs.cond z (u.both Runs.empty) v).cast
  intro j
  cases eq : p (a j) (x j) <;> simp [eq,optional]

#print axioms Runs.all

end Hazard.Machine
