import ColorClock

/-! Eagerly store a list of key-value pairs. Repetition in the list of
queries is harmless because all occurrences store the same answer. -/
namespace Hazard.Build.Costed
open BinaryField.Scan
variable {A B : Type} [DecidableEq A]

def fill (xs : List A) (f : A → Job B) :=
  collect (fun a => one (fun b => (a,b)) (f a)) xs

def look (fallback : B) (a : A) : List (A × B) → Job B
  | [] => ⟨fallback,1⟩
  | (x,v) :: xs =>
    if a = x then ⟨v,2⟩ else
      let z := look fallback a xs
      ⟨z.out,z.cost+3⟩

theorem look_le (d : B) (a : A) (xs : List (A × B)) :
    (look d a xs).cost ≤ loop xs.length 0 := by
  induction xs with
  | nil => simp [look,loop]
  | cons x xs ih =>
    obtain ⟨x,v⟩ := x
    simp only [look,List.length_cons,loop,Nat.succ_mul] at *
    split <;> simp only <;> omega

theorem fill_eq (xs : List A) (f : A → Job B) (d : B) (a : A) (h : a ∈ xs) :
    (look d a (fill xs f).out).out = (f a).out := by
  simp only [fill,collect_eq,one]
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.map_cons,look]
    split
    · subst x; rfl
    · exact ih ((List.mem_cons.mp h).resolve_left (by assumption))

omit [DecidableEq A] in
theorem fill_spec (xs : List A) (f : A → Job B) (c : ℕ) (h : ∀ a, (f a).cost ≤ c) :
    (fill xs f).out.length = xs.length ∧ (fill xs f).cost ≤ loop xs.length (c+1) := by
  refine ⟨by simp only [fill,collect_eq,List.length_map],?_⟩
  exact collect_le _ _ _ (fun a _ => Nat.add_le_add_right (h a) _)

def freeze (xs : List A) (d : B) (f : A → B) :=
  let v := fill xs (fun a => ⟨f a,1⟩)
  Job.mk (fun a => (look d a v.out).out) v.cost

theorem freeze_eq (xs : List A) (full : ∀ a, a ∈ xs) (d : B) (f : A → B) :
    (freeze xs d f).out = f :=
  funext fun a => fill_eq xs (fun i => ⟨f i,1⟩) d a (full a)

theorem freeze_le (xs : List A) (d : B) (f : A → B) :
    (freeze xs d f).cost ≤ loop xs.length 2 :=
  (fill_spec xs (fun i => ⟨f i,1⟩) 1 (fun _ => le_rfl)).2

end Hazard.Build.Costed
