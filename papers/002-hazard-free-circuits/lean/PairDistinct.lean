import PairWords

/-! Duplicate removal and first position by scanning the stored list. -/
namespace Hazard.Machine
open Cell

variable {I : Type} {t : Task I} {A : I → Type} [∀ i, DecidableEq (A i)]
    {e : ∀ i, A i → Cell} {xs : ∀ i, List (A i)} {x : ∀ i, A i}

theorem Checks.mem (c : Checks t e) (h : Runs t (fun i => series (e i) (xs i)))
    (l : Fits t (fun i => (xs i).length)) (u : Runs t (fun i => e i (x i))) :
    Runs t (fun i => Cell.flag (decide (x i ∈ xs i))) := by
  apply (Runs.any (fun i y => decide (y = x i)) h l
    (fun a z _ v => c a z (fun j => x (a j)) v (u.pull a))).cast
  intro i
  exact congrArg Cell.flag (Bool.eq_iff_iff.mpr (by simp))

theorem Checks.dedup (c : Checks t e) (h : Runs t (fun i => series (e i) (xs i)))
    (l : Fits t (fun i => (xs i).length)) :
    Runs t (fun i => series (e i) (xs i).dedup) := by
  apply Runs.back (fun i p => series (e i) p.dedup) h l Runs.empty
  intro J s a x p hp u v
  have B : Fits s (fun j => (p j).dedup.length) := (l.pull a).mono fun j =>
    (List.dedup_sublist _).length_le.trans ((List.suffix_cons _ _).trans (hp j)).length_le
  have E := Checks.mem (xs:=fun j => (p j).dedup) (x:=x) (c.pull a) v B u
  apply (Runs.cond E v (u.both v)).cast
  intro j
  by_cases hx : x j ∈ p j
  · simp [hx,List.dedup_cons_of_mem hx]
  · simp [hx,List.dedup_cons_of_not_mem hx]

theorem Checks.pos (c : Checks t e) (h : Runs t (fun i => series (e i) (xs i)))
    (l : Fits t (fun i => (xs i).length)) (u : Runs t (fun i => e i (x i))) :
    Count t (fun i => (xs i).idxOf (x i)) := by
  refine ⟨?_,l.mono fun _ => List.idxOf_le_length ..⟩
  apply Runs.back (fun i p => num (p.idxOf (x i))) h l Runs.empty
  intro J s a z p _ U v
  have E := c a z (fun j => x (a j)) U (u.pull a)
  apply (Runs.cond E Runs.empty (Runs.empty.both v)).cast
  intro j
  by_cases hx : z j = x (a j)
  · simp [List.idxOf_cons,hx]
  · simp [List.idxOf_cons,hx,Ne.symm hx]

#print axioms Checks.dedup

end Hazard.Machine
