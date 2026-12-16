import PairCopy

/-! Running a left-to-right scan. A growing prefix is a proof index
only. A right projection advances to the next payload. -/
namespace Hazard.Machine
open Cell

variable {I : Type} {t : Task I} {A : I → Type}
    {xs : ∀ i, List (A i)} {e : ∀ i, A i → Cell}

theorem Runs.forward (v : ∀ i, List (A i) → Cell)
    (h : Runs t (fun i => series (e i) (xs i))) (len : Fits t (fun i => (xs i).length))
    (start : Runs t (fun i => v i []))
    (step : ∀ {J : Type} {s : Task J} (a : Access s t)
      (p : ∀ j, List (A (a j))) (x : ∀ j, A (a j)),
      (∀ j, p j ++ [x j] <+: xs (a j)) →
      Runs s (fun j => v (a j) (p j)) → Runs s (fun j => e (a j) (x j)) →
      Runs s (fun j => v (a j) (p j ++ [x j]))) :
    Runs t (fun i => v i (xs i)) := by
  let f (i : I) (k : ℕ) := v i ((xs i).take k)
  have st {J : Type} {s : Task J} (a : Access s t) (k : J → ℕ)
      (le : ∀ j, k j < (xs (a j)).length) (c : Runs s (fun j => num (k j)))
      (r : Runs s (fun j => f (a j) (k j))) : Runs s (fun j => f (a j) (k j+1)) := by
    let x (j : J) := (xs (a j))[k j]'(le j)
    let p (j : J) := (xs (a j)).take (k j)
    have E (j : J) : (xs (a j)).take (k j+1) = p j ++ [x j] :=
      List.take_succ_eq_append_getElem (le j)
    have q := (h.pull a).slide c ((len.pull a).mono (fun j => (le j).le))
    have U : Runs s (fun j => e (a j) (x j)) := by
      apply q.fst.cast
      intro j
      simp only [series,shift,← List.map_drop,List.drop_eq_getElem_cons (le j)]
      rfl
    have H := step a p x (fun j => (E j) ▸ List.take_prefix _ _) r U
    exact H.cast fun j => congrArg (v (a j)) (E j).symm
  have H := Runs.repeat _ f (h.length len).read len (start.cast fun _ => by simp [f]) st
  exact H.cast fun _ => by simp [f]

theorem Runs.back (v : ∀ i, List (A i) → Cell)
    (h : Runs t (fun i => series (e i) (xs i))) (len : Fits t (fun i => (xs i).length))
    (start : Runs t (fun i => v i []))
    (step : ∀ {J : Type} {s : Task J} (a : Access s t)
      (x : ∀ j, A (a j)) (p : ∀ j, List (A (a j))),
      (∀ j, x j :: p j <:+ xs (a j)) →
      Runs s (fun j => e (a j) (x j)) → Runs s (fun j => v (a j) (p j)) →
      Runs s (fun j => v (a j) (x j :: p j))) :
    Runs t (fun i => v i (xs i)) := by
  have H : Runs t (fun i => v i ((xs i).foldr List.cons [])) := by
    apply Runs.fold (B:=fun i => List (A i)) xs e v (fun _ => []) (fun _ => List.cons) h len start
    intro J s a x p hs u r
    simp only [cons_id] at r ⊢
    exact step a x p hs u r
  simpa only [cons_id] using H

#print axioms Runs.forward

end Hazard.Machine
