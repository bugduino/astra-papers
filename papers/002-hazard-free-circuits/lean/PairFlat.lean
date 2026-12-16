import PairLists

/-! Mapping and concatenating lists whose elements have nontrivial
encodings. Intermediate lengths are bounded separately. -/
namespace Hazard.Machine
open Cell

variable {I : Type} {t : Task I} {A B : I → Type} {xs : ∀ i, List (A i)}
    {e : ∀ i, A i → Cell} {d : ∀ i, B i → Cell}

theorem Runs.map (f : ∀ i, A i → B i)
    (h : Runs t (fun i => series (e i) (xs i))) (len : Fits t (fun i => (xs i).length))
    (each : ∀ {J : Type} {s : Task J} (a : Access s t) (x : ∀ j, A (a j)),
      (∀ j, x j ∈ xs (a j)) → Runs s (fun j => e (a j) (x j)) →
      Runs s (fun j => d (a j) (f (a j) (x j)))) :
    Runs t (fun i => series (d i) ((xs i).map (f i))) :=
  (Runs.mapList (fun i x => d i (f i x)) h len each).cast fun _ => by simp [series,Function.comp_def]

theorem Runs.append {ys : ∀ i, List (A i)} (h : Runs t (fun i => series (e i) (xs i)))
    (len : Fits t (fun i => (xs i).length)) (k : Runs t (fun i => series (e i) (ys i))) :
    Runs t (fun i => series (e i) (xs i ++ ys i)) :=
  (Runs.extend e h len k (fun _ _ _ u => u)).cast fun _ => by
    simp [series,line,List.foldr_append,List.foldr_map,Function.comp_def]

theorem Runs.flat (f : ∀ i, A i → List (B i))
    (h : Runs t (fun i => series (e i) (xs i))) (len : Fits t (fun i => (xs i).length))
    (each : ∀ {J : Type} {s : Task J} (a : Access s t) (x : ∀ j, A (a j)),
      (∀ j, x j ∈ xs (a j)) → Runs s (fun j => e (a j) (x j)) →
      Runs s (fun j => series (d (a j)) (f (a j) (x j))) ∧
      Fits s (fun j => (f (a j) (x j)).length)) :
    Runs t (fun i => series (d i) ((xs i).flatMap (f i))) := by
  apply Runs.back (fun i l => series (d i) (l.flatMap (f i))) h len Runs.empty
  intro J s a x p H u v
  obtain ⟨z,l⟩ := each a x (fun j => (H j).subset (by simp)) u
  exact z.append l v

theorem Runs.attach (h : Runs t (fun i => series (e i) (xs i))) :
    Runs t (fun i => series (fun x => e i x.val) (xs i).attach) := by
  apply h.cast
  intro i
  simp [series]

#print axioms Runs.flat

end Hazard.Machine
