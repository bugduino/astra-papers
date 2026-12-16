import PairProfiles

/-! A Cartesian product whose choices depend on the coordinate.
The implementation concatenates lists of encoded values, never calling
a semantic function at runtime. -/
namespace Hazard.Machine
open Cell Build Costed Costed.ScheduleRows

variable {T : Type} {D : T → Type} [DecidableEq T]

def drow (e : ∀ i, D i → Cell) (l : List T) (v : ∀ i ∈ l, D i) :=
  series (fun j => e j.val (v j.val j.property)) l.attach

theorem drow_cons (e : ∀ i, D i → Cell) {l : List T} {x : T} (h : x ∉ l)
    (a : D x) (v : ∀ i ∈ l, D i) :
    drow e (x::l) (List.Pi.cons x l a v) = Cell.pair (e x a) (drow e l v) := by
  simp only [drow,series,List.attach_cons,List.map_cons,List.map_map,Function.comp_apply]
  have E (j : {y // y ∈ l}) : j.val ≠ x := fun H => h (H ▸ j.property)
  simp only [List.Pi.cons_def,dif_pos rfl]
  apply congrArg (Cell.pair (e x a))
  apply congrArg line
  apply List.map_congr_left
  intro j _
  simp [E j]

omit [DecidableEq T] in
theorem drow_all (e : ∀ i, D i → Cell) (l : List T) (h : ∀ i, i ∈ l) (v : ∀ i ∈ l, D i) :
    drow e l v = series (fun j => e j (v j (h j))) l := by
  unfold drow series
  have E : l.attach.map (fun j => e j.val (v j.val (h j.val))) =
      l.map (fun j => e j (v j (h j))) := by
    exact List.attach_map_val (f:=fun j => e j (v j (h j)))
  exact congrArg line E

theorem drow_grow (v : ∀ i, List (D i)) (pos : ∀ i, 0 < (v i).length)
    {p l : List T} (h : p <:+ l) : (p.pi v).length ≤ (l.pi v).length := by
  obtain ⟨xs,rfl⟩ := h
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [List.cons_append,cross_len v (x :: (xs ++ p)),List.map_cons,List.prod_cons,← cross_len]
    exact ih.trans (Nat.le_mul_of_pos_left _ (pos x))

theorem drow_eq (e : ∀ i, D i → Cell) (v : ∀ i, List (D i)) {x : T} {l : List T} (h : x ∉ l) :
    series (fun p => Cell.pair (e x p.1) (drow e l p.2)) (v x ×ˢ List.pi l v) =
      series (drow e (x::l)) (List.pi (x::l) v) := by
  rw [← cross_eq v (x::l),crossRows]
  simp only [pair_eq,cross_eq,series,List.map_map,Function.comp_def,drow_cons e h]



variable {I : Type} {t : Task I} {A : I → Type} [∀ i, DecidableEq (A i)]
    {B : ∀ i, A i → Type} {e : ∀ i, A i → Cell}
    {d : ∀ i x, B i x → Cell} {l : ∀ i, List (A i)} {v : ∀ i x, List (B i x)}

theorem Runs.choices (source : Runs t (fun i => series (e i) (l i)))
    (length : Fits t (fun i => (l i).length)) (unique : ∀ i, (l i).Nodup)
    (pos : ∀ i x, 0 < (v i x).length) (size : Fits t (fun i => ((l i).pi (v i)).length))
    (each : ∀ {J : Type} {s : Task J} (a : Access s t) (x : ∀ j, A (a j)),
      Runs s (fun j => e (a j) (x j)) → Runs s (fun j => series (d (a j) (x j)) (v (a j) (x j))) ∧
        Fits s (fun j => (v (a j) (x j)).length)) :
    Runs t (fun i => series (drow (d i) (l i)) ((l i).pi (v i))) := by
  apply Runs.back (fun i p => series (drow (d i) p) (p.pi (v i))) source length
    (Runs.literal (Cell.pair nil nil))
  intro J s a x p H w r
  have B : Fits s (fun j => ((p j).pi (v (a j))).length) :=
    (size.pull a).mono fun j => drow_grow _ (pos _) ((List.suffix_cons _ _).trans (H j))
  obtain ⟨U,L⟩ := each a x w
  apply (Runs.cross (fun j y z => Cell.pair (d (a j) (x j) y) (drow (d (a j)) (p j) z)) U L r B
    (fun _ _ _ _ _ y z => y.both z)).cast
  intro j
  exact drow_eq _ _ (List.nodup_cons.mp ((unique (a j)).sublist (H j).sublist)).1

#print axioms Runs.choices

end Hazard.Machine
