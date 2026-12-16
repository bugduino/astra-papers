import LayoutAddresses

/-! Composition rules for batches of output rows. Counts, row
widths and field reads are all programs on the same stack machine. -/
namespace Study003.Stacks.Layout
open Fast Graph
variable {A B : Type} [Size A] [Wire A] [Size B] [Wire B]

structure Sheet (rs : A → Rows Address) (d : A → Address) : Prop where
  rows : Fast (fun x => (rs x).length)
  width : Fast (fun z : A × ℕ => spanAt (rs z.1) z.2)
  cell : Fast (fun z : A × Place => value (rs z.1) (d z.1) z.2)

namespace Sheet
variable {d : A → Address} {r s : A → Rows Address}

omit [Wire A] [Wire B] in
theorem pull {f : B → A} (h : Sheet r d) (k : Fast f) :
    Sheet (fun x => r (f x)) (fun x => d (f x)) :=
  ⟨k.trans h.rows,(k.par same).trans h.width,(k.par same).trans h.cell⟩

theorem nil (h : Fast d) : Sheet (fun _ => []) d :=
  ⟨const zero,const zero,first.trans h⟩

theorem cond {f : A → Bool} (k : Fast f) (h : Sheet r d) (j : Sheet s d) :
    Sheet (fun x => if f x then r x else s x) d := by
  refine ⟨(k.cond h.rows j.rows).cast ?_,((first.trans k).cond h.width j.width).cast ?_,
    ((first.trans k).cond h.cell j.cell).cast ?_⟩
  all_goals intro z; split <;> rfl

theorem append (h : Sheet r d) (j : Sheet s d) :
    Sheet (fun x => r x ++ s x) d := by
  constructor
  · exact (h.rows.plus j.rows).cast fun _ => List.length_append.symm
  · have l : Fast (fun z : A × ℕ => (r z.1).length) := first.trans h.rows
    have i : Fast (fun z : A × ℕ => z.2) := second
    apply ((i.lt l).cond h.width ((first.pair (i.minus l)).trans j.width)).cast
    rintro ⟨x,i⟩
    by_cases H : i < (r x).length
    · simp [spanAt,H,List.getElem?_append_left H]
    · simp [spanAt,H,List.getElem?_append_right (le_of_not_gt H)]
  · have l : Fast (fun z : A × Place => (r z.1).length) := first.trans h.rows
    have i : Fast (fun z : A × Place => z.2.1) := second.trans first
    have p : Fast (fun z : A × Place => z.2.2) := second.trans second
    have tail := (first.pair ((i.minus l).pair p)).trans j.cell
    apply ((i.lt l).cond h.cell tail).cast
    rintro ⟨x,i,a⟩
    by_cases H : i < (r x).length
    · simp [value,H,List.getElem?_append_left H]
    · simp [value,H,List.getElem?_append_right (le_of_not_gt H)]

structure Line (v : A → List Address) (d : A → Address) : Prop where
  len : Fast (fun x => (v x).length)
  get : Fast (fun z : A × ℕ => (v z.1)[z.2]?.getD (d z.1))

variable {v : A → List Address}

theorem Line.nil (h : Fast d) : Line (fun _ => []) d := ⟨const zero, first.trans h⟩

theorem Line.cons {u : A → Address} (f : Fast u) (g : Line v d) :
    Line (fun x => u x :: v x) d := by
  refine ⟨g.len.trans inc,?_⟩
  apply ((second.trans empty).cond (first.trans f) ((same.par dec).trans g.get)).cast
  rintro ⟨a,_|i⟩ <;> simp

theorem single (h : Fast d) (k : Line v d) : Sheet (fun x => [v x]) d := by
  refine ⟨const (lit 1),?_,?_⟩
  · apply ((second.trans empty).cond (first.trans k.len) (const zero)).cast
    rintro ⟨x,_|i⟩ <;> simp [spanAt]
  · have i : Fast (fun z : A × Place => z.2.1) := second.trans first
    have j : Fast (fun z : A × Place => z.2.2) := second.trans second
    apply ((i.trans empty).cond ((first.pair j).trans k.get) (first.trans h)).cast
    rintro ⟨x,(_|i),a⟩ <;> simp [value]

end Sheet
end Study003.Stacks.Layout
