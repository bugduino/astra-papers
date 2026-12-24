import Steps
noncomputable section
namespace Candidate.Row
open Finset
open scoped Classical
namespace Sweep
variable {X I A : Type} [Fintype I] (w : X → I → A)
  (o : I ↪ ℕ) (D : Finset I)

def past (i : I) := univ.filter (fun j => o j < o i)

def Rule : Prop := ∀ (i : I) (x : X),
    (i ∈ D → ∀ a : A, ∃ y, (∀ j, o j < o i → w y j = w x j) ∧ w y i = a) ∧
    (i ∉ D → ∀ y, (∀ j, o j < o i → w y j = w x j) → w y i = w x i)

def chosen (e : Finset I → ℕ) :=
  univ.filter (fun i => e (insert i (past o i)) < e (past o i))

theorem prev_eq (i : I) (x y : X) :
    readRows (past o i) (w y) = readRows (past o i) (w x) ↔
      ∀ j, o j < o i → w y j = w x j := by
  constructor
  · intro h j hj
    exact congrFun h ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  · intro h
    exact funext fun j => h j.val (mem_filter.mp j.property).2

omit [Fintype I] in
theorem insert_eq (V : Finset I) (i : I) (x y : X) :
    readRows (insert i V) (w y) = readRows (insert i V) (w x) ↔
    readRows V (w y) = readRows V (w x) ∧ w y i = w x i := by
  constructor
  · intro h
    exact ⟨funext fun j => congrFun h ⟨j.val,mem_insert_of_mem j.property⟩,
      congrFun h ⟨i,mem_insert_self _ _⟩⟩
  · intro h
    funext j
    obtain ⟨j,hj⟩ := j
    rcases mem_insert.mp hj with rfl|e
    · exact h.2
    exact congrFun h.1 ⟨j,e⟩

variable [Fintype X] [Fintype A]
omit [Fintype I] [Fintype A] in
theorem possible {P : Type} (f : X → P) (g : X → A) (x : X) (a : A) :
    a ∈ extending f g x ↔ ∃ y, f y = f x ∧ g y = a := by
  simp [extending]

theorem from_counts (e : Finset I → ℕ) (hq : 1 < Fintype.card A)
    (H : ∀ V : Finset I, ∀ x, countAt (fun z => readRows V (w z)) x = Fintype.card A ^ e V) :
    Rule w o (chosen o e) := by
  intro i x
  let V := past o i
  let f := fun z => readRows V (w z)
  let g := fun z => w z i
  have E (y : X) : countAt (fun z => (f z,g z)) y = Fintype.card A ^ e (insert i V) := by
    rw [← H (insert i V) y]
    unfold countAt
    congr 1
    ext z
    simp only [f,g,mem_filter,Prod.mk.injEq,insert_eq]
  have C := count_next f g x E
  have Hx : g x ∈ extending f g x := mem_image.mpr ⟨x,by simp,rfl⟩
  have K := step_constant hq ((H V x).symm.trans C)
    (card_pos.mpr ⟨_,Hx⟩) (card_le_univ _)
  have D : i ∈ chosen o e ↔ e (insert i V) < e V := by simp [V,chosen]
  constructor
  · intro h a
    rw [if_neg (not_le.mpr (D.mp h))] at K
    have ha : a ∈ extending f g x := by rw [eq_univ_of_card _ K]; simp
    obtain ⟨y,hy,he⟩ := (possible f g x a).mp ha
    exact ⟨y,(prev_eq w o i x y).mp hy,he⟩
  · intro h y hy
    rw [if_pos (le_of_not_gt (mt D.mpr h))] at K
    have Hy : g y ∈ extending f g x := (possible f g x _).mpr
      ⟨y,(prev_eq w o i x y).mpr hy,rfl⟩
    exact card_le_one.mp K.le _ Hy _ Hx
end Sweep
end Candidate.Row
