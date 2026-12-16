import OrderStream

/-! Lexicographic comparisons for lists of lists. Compare natural
indices by deleting a successor on each side until one reaches zero. -/
namespace Hazard.Build.Costed.ScheduleRows
open Fast Public Packing Tables BinaryField.Scan
variable {T U : Type} {n k b a d : ℕ}

def below : ℕ → ℕ → Job Bool
  | _,0 => ⟨false,1⟩
  | 0,_+1 => ⟨true,1⟩
  | x+1,y+1 =>
    let t := below x y
    ⟨t.out,t.cost+1⟩

theorem below_spec (x y : ℕ) :
    ((below x y).out = true ↔ x < y) ∧ (below x y).cost ≤ x+1 := by
  induction x generalizing y with
  | zero => cases y <;> simp [below]
  | succ x ih =>
    cases y with
    | zero => simp [below]
    | succ y => simp [below,(ih y).1,(ih y).2]

def before (f : T → T → Job Bool) : List T → List T → Job Bool
  | _,[] => ⟨false,1⟩
  | [],_::_ => ⟨true,1⟩
  | x :: xs,y :: ys =>
    let a := f x y
    let b := f y x
    if a.out then ⟨true,a.cost+1⟩
    else if b.out then ⟨false,a.cost+b.cost+2⟩
    else
      let z := before f xs ys
      ⟨z.out,z.cost+(a.cost+b.cost)+3⟩

theorem before_ok [LinearOrder T] {f : T → T → Job Bool}
    (ok : ∀ x y, (f x y).out = true ↔ x < y) (xs ys : List T) :
    (before f xs ys).out = true ↔ xs < ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [before,List.nil_lt_cons]
  | cons x xs ih =>
    cases ys with
    | nil => simp [before,List.not_lt_nil]
    | cons y ys =>
      rw [before,List.cons_lt_cons_iff]
      simp only [ok]
      split
      next h => simp [h]
      next h =>
        split
        next g => simp [h,ne_of_gt g]
        next g =>
          have e := le_antisymm (le_of_not_gt g) (le_of_not_gt h)
          simp [h,e,ih]

theorem before_le (f : T → T → Job Bool) (xs ys : List T)
    (h : ∀ x ∈ xs, ∀ y ∈ ys, (f x y).cost ≤ a ∧ (f y x).cost ≤ a) :
    (before f xs ys).cost ≤ loop xs.length (a+a) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [before,loop]
  | cons x xs ih =>
    cases ys with
    | nil => simp [before,loop]
    | cons y ys =>
      obtain ⟨L,R⟩ := h x List.mem_cons_self y List.mem_cons_self
      have E := ih ys (fun i u j v => h i (List.mem_cons_of_mem _ u) j (List.mem_cons_of_mem _ v))
      simp only [List.length_cons,loop,Nat.succ_mul] at *
      rw [before]
      split_ifs <;> simp only <;> omega

def putBy (f : T → T → Job Bool) (x : T) : List T → Job (List T)
  | [] => ⟨[x],1⟩
  | y :: ys =>
    let u := f x y
    let v := f y x
    if u.out then ⟨x :: y :: ys,u.cost+1⟩
    else if v.out then
      let z := putBy f x ys
      ⟨y :: z.out,z.cost+(u.cost+v.cost)+3⟩
    else ⟨y :: ys,u.cost+v.cost+2⟩

def sortBy (f : T → T → Job Bool) : List T → Job (List T)
  | [] => ⟨[],1⟩
  | x :: xs =>
    let t := sortBy f xs
    let z := putBy f x t.out
    ⟨z.out,t.cost+z.cost+1⟩

section
variable [LinearOrder T] {f : T → T → Job Bool}

theorem putBy_eq (ok : ∀ x y, (f x y).out = true ↔ x < y) (x : T) (ys : List T) :
    (putBy f x ys).out = (place x ys).out := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [putBy,place]
    simp only [ok]
    rcases lt_trichotomy x y with h|h|h
    · simp [h]
    · simp [h]
    · simp [h,not_lt_of_ge h.le,ne_of_gt h,ih]

theorem sortBy_eq (ok : ∀ x y, (f x y).out = true ↔ x < y) (xs : List T) :
    (sortBy f xs).out = (reorder xs).out := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [sortBy,reorder,ih,putBy_eq ok]

end

theorem putBy_le {f : T → T → Job Bool} (cost : ∀ x y, (f x y).cost ≤ a)
    (x : T) (ys : List T) :
    (putBy f x ys).cost ≤ loop ys.length (a+a) := by
  induction ys with
  | nil => simp [putBy,loop]
  | cons y ys ih =>
    have u := cost x y
    have v := cost y x
    simp only [loop,List.length_cons,Nat.succ_mul] at *
    rw [putBy]
    split_ifs <;> simp only <;> omega

theorem sortBy_le [LinearOrder T] {f : T → T → Job Bool}
    (ok : ∀ x y, (f x y).out = true ↔ x < y)
    (cost : ∀ x y, (f x y).cost ≤ a) (xs : List T) (le : xs.length ≤ d) :
    (sortBy f xs).cost ≤ loop xs.length (loop d (a+a)) := by
  induction xs with
  | nil => simp [sortBy,loop]
  | cons x xs ih =>
    rw [List.length_cons] at le
    specialize ih (by omega)
    have len : (sortBy f xs).out.length ≤ d := by
      rw [sortBy_eq ok]
      exact (reorder_ok xs).2.2.1.trans (by omega)
    have u := (putBy_le cost x (sortBy f xs).out).trans (loop_le len le_rfl)
    rw [sortBy]
    simp only [loop,List.length_cons,Nat.succ_mul] at *
    omega

def measuredOrder [LinearOrder U] (key : T → U) (test : U → U → Job Bool) (xs : List T) :=
  sortBy (fun x y => test (key x) (key y)) xs

theorem measured_ok [Fintype T] [LinearOrder U] (key : T → U) (inj : Function.Injective key)
    (test : U → U → Job Bool) (ok : ∀ x y, (test x y).out = true ↔ x < y)
    (cost : ∀ x y, (test (key x) (key y)).cost ≤ a)
    (xs : List T) (full : ∀ x, x ∈ xs) (le : xs.length ≤ d) :
    (measuredOrder key test xs).out = (orderedList key inj).val ∧
    (measuredOrder key test xs).cost ≤ loop d (loop d (a+a)) := by
  letI := LinearOrder.lift' key inj
  let f := fun x y => test (key x) (key y)
  have he : ∀ x y, (f x y).out = true ↔ x < y := fun x y => ok (key x) (key y)
  exact ⟨(sortBy_eq he xs).trans (ordered_ok key inj xs full).1,
    (sortBy_le he cost xs le).trans (loop_le le le_rfl)⟩

end Hazard.Build.Costed.ScheduleRows
