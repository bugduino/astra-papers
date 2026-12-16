import PairMachine

/-! A single body works for every iteration, including when a table or the
accumulated value changes type with the parameters. The suffix witness
is available to the proof only. -/
namespace Hazard.Machine
open Cell

variable {I : Type} {t : Task I} {A B : I → Type}
def series {A : Type} (e : A → Cell) (xs : List A) : Cell := line (xs.map e)

@[simp] theorem series_nil {A : Type} (e : A → Cell) : series e [] = nil := rfl
@[simp] theorem series_cons {A : Type} (e : A → Cell) (a : A) (xs : List A) :
    series e (a::xs) = Cell.pair (e a) (series e xs) := rfl

structure Visit (xs : ∀ i, List (A i)) where
  ix : I
  hd : A ix
  tl : List (A ix)
  suffix : (hd :: tl) <:+ xs ix

theorem Runs.fold (xs : ∀ i, List (A i)) (enc : ∀ i, A i → Cell)
    (val : ∀ i, B i → Cell) (z : ∀ i, B i) (f : ∀ i, A i → B i → B i)
    (source : Runs t (fun i => series (enc i) (xs i)))
    (length : Fits t (fun i => (xs i).length))
    (start : Runs t (fun i => val i (z i)))
    (body : ∀ {J : Type} {s : Task J} (a : Access s t)
      (x : ∀ j, A (a j)) (us : ∀ j, List (A (a j))),
      (∀ j, (x j :: us j) <:+ xs (a j)) →
      Runs s (fun j => enc (a j) (x j)) →
      Runs s (fun j => val (a j) ((us j).foldr (f (a j)) (z (a j)))) →
      Runs s (fun j => val (a j) (f (a j) (x j) ((us j).foldr (f (a j)) (z (a j)))))) :
    Runs t (fun i => val i ((xs i).foldr (f i) (z i))) := by
  let env : Visit xs → Cell := fun v =>
    Cell.pair (t.env v.ix) (Cell.pair (enc v.ix v.hd)
      (val v.ix (v.tl.foldr (f v.ix) (z v.ix))))
  let s : Task (Visit xs) := ⟨env,fun v => t.base v.ix,fun v => t.large v.ix⟩
  let a : Access s t := ⟨Visit.ix,fun _ => rfl,Runs.input.fst⟩
  obtain ⟨r,hr,d,hd⟩ := body a Visit.hd Visit.tl Visit.suffix Runs.input.snd.fst Runs.input.snd.snd
  obtain ⟨p,hp,bp⟩ := source
  obtain ⟨q,hq,bq⟩ := start
  have B : Fits t (fun i => (t.base i)^d) := ⟨d,fun _ => le_rfl⟩
  have H (i : I) (ys : List (A i)) (he : ys <:+ xs i) :
      let y := sweep (run r) (t.env i) (run q (t.env i)) (ys.map (enc i))
      y.1 = val i (ys.foldr (f i) (z i)) ∧
      y.2 ≤ (run q (t.env i)).2 + 1 + ys.length * (t.base i^d + 6) := by
    induction ys with
    | nil => simp [sweep,hq]
    | cons x ys ih =>
      have u := ih ((List.suffix_cons _ _).trans he)
      let v : Visit xs := ⟨i,x,ys,he⟩
      have vv : (run r (Cell.pair (t.env i) (Cell.pair (enc i x)
          (val i (ys.foldr (f i) (z i)))))).1 = val i (f i x (ys.foldr (f i) (z i))) := hr v
      have tt : (run r (Cell.pair (t.env i) (Cell.pair (enc i x)
          (val i (ys.foldr (f i) (z i)))))).2 ≤ t.base i ^ d := hd v
      simp only [List.map_cons,sweep,List.foldr_cons,u.1,vv,List.length_cons,Nat.succ_mul]
      exact ⟨trivial,by have := u.2; omega⟩
  refine ⟨.fold p q r,fun i => ?_,
    ((bp.plus ((bq.plus (.const 1)).plus (length.times (B.plus (.const 6))))).plus (.const 1)).mono
      fun i => ?_⟩
  · simp only [run,hp,series,spine_line]
    exact (H i _ (List.suffix_refl _)).1
  · simp only [run,hp,series,spine_line]
    exact Nat.add_le_add_right (Nat.add_le_add_left (H i _ (List.suffix_refl _)).2 _) _



theorem Runs.repeat (n : I → ℕ) (v : I → ℕ → Cell)
    (clock : Runs t (fun i => num (n i))) (length : Fits t n)
    (init : Runs t (fun i => v i 0))
    (step : ∀ {J : Type} {s : Task J} (a : Access s t) (k : J → ℕ),
      (∀ j, k j < n (a j)) →
      Runs s (fun j => num (k j)) → Runs s (fun j => v (a j) (k j)) →
      Runs s (fun j => v (a j) (k j+1))) :
    Runs t (fun i => v i (n i)) := by
  let xs (i : I) := List.replicate (n i) nil
  let f (_ : I) (_ : Cell) (k : ℕ) := k+1
  let val (i : I) (k : ℕ) := Cell.pair (num k) (v i k)
  have count (i : I) (l : List Cell) : l.foldr (f i) 0 = l.length := by
    induction l <;> simp_all only [List.foldr_nil,List.length_nil,List.foldr_cons,List.length_cons,f]
  have source : Runs t (fun i => series id (xs i)) := clock.cast (by simp [series,xs,num])
  have len : Fits t (fun i => (xs i).length) := length.mono (by simp [xs])
  have loop : Runs t (fun i => val i ((xs i).foldr (f i) 0)) := by
    apply Runs.fold (A:=fun _ => Cell) (B:=fun _ => ℕ) xs (fun _ => id) val (fun _ => 0) f
      source len (Runs.empty.both init)
    intro J s a x us h _ u
    have le (j : J) : (us j).foldr (f (a j)) 0 < n (a j) := by
      simpa only [count,List.length_cons,xs,List.length_replicate] using (h j).length_le
    have y := step a _ le u.fst u.snd
    exact (Runs.empty.both u.fst).both y
  exact loop.snd.cast (fun i => by simp [val,Cell.right,count,xs])

theorem Runs.mapList {xs : ∀ i, List (A i)} {enc : ∀ i, A i → Cell}
    (f : ∀ i, A i → Cell) (source : Runs t (fun i => series (enc i) (xs i)))
    (length : Fits t (fun i => (xs i).length))
    (body : ∀ {J : Type} {s : Task J} (a : Access s t) (x : ∀ j, A (a j)),
      (∀ j, x j ∈ xs (a j)) → Runs s (fun j => enc (a j) (x j)) → Runs s (fun j => f (a j) (x j))) :
    Runs t (fun i => series (f i) (xs i)) := by
  have H := Runs.fold (B:=fun _ => Cell) xs enc (fun _ => id) (fun _ => nil)
    (fun i x v => Cell.pair (f i x) v) source length Runs.empty
    (fun a x _ h u r => (body a x (fun j => (h j).subset (by simp)) u).both r)
  apply H.cast
  intro i
  induction xs i with
  | nil => rfl
  | cons x ys ih => exact congrArg (Cell.pair (f i x)) ih

#print axioms Runs.repeat

end Hazard.Machine
