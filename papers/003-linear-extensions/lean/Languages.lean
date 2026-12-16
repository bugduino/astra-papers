import Domain

/-!
The four binary decision problems. All four reject malformed encodings.
For such strings the positive counter has no witness and the negative
counter has exactly one, so neither equality nor strict majority holds.
-/
namespace Study003.Language
open Domain Uniform Orders Representation Gates Tape

inductive Mode where
  | tie
  | greater

def compare {T : Type} [LT T] (m : Mode) (x y : T) : Prop :=
  match m with
  | .tie => x = y
  | .greater => x > y

def question {A : Type} [Fintype A] (R : A → A → Prop) (z : Bool → A)
    (t : Test) (m : Mode) : Prop :=
  match t with
  | .leaf => compare m (extensions (leaf R (z true))) (extensions (leaf R (z false)))
  | .order => compare m (prob R (z false) (z true)) (1/2)

/-- A language of binary strings. Its definition refers only to the
encoded order, its marked vertices and the mathematical comparison. -/
def yes (t : Test) (m : Mode) (xs : List Bool) : Prop :=
  xs.length = bitCost (orderSize xs) ∧
    ∃ (A : Type) (_ : Fintype A) (R : A → A → Prop) (z : Bool → A),
      Describes xs R z ∧ Instance R z ∧ question R z t m

theorem on_instance {A : Type} [Fintype A] {R : A → A → Prop} {z : Bool → A}
    {xs : List Bool} (hd : Describes xs R z) (h : Instance R z) (t : Test) (m : Mode) :
    question R z t m ↔ compare m (Uniform.gap xs t) 0 := by
  obtain ⟨le,lg,oe,og⟩ := membership hd h.distinct h.exists_ext
  cases t <;> cases m
  · simpa only [question,compare,extensions,Fintype.card_option] using le
  · simpa only [question,compare,extensions,Fintype.card_option] using lg
  · exact oe
  · exact og

theorem spec (xs : List Bool) (t : Test) (m : Mode) :
    yes t m xs ↔ Good xs ∧ compare m (Uniform.gap xs t) 0 := by
  constructor
  · rintro ⟨len,A,fa,R,z,hd,h,q⟩
    exact ⟨⟨len,A,fa,R,z,hd,h⟩,(on_instance hd h t m).mp q⟩
  · rintro ⟨⟨len,A,fa,R,z,hd,h⟩,s⟩
    exact ⟨len,A,fa,R,z,hd,h,(on_instance hd h t m).mpr s⟩

def endpoint (t : Test) (positive : Bool) :=
  match t with
  | .leaf => positive
  | .order => !positive

def check (xs : List Bool) (t : Test) (positive : Bool) (w : Env (Uniform.width xs.length)) :=
  if Domain.accepts xs then (Uniform.run xs t (endpoint t positive) w).value
  else !positive && decide (∀ i, w i = false)

def total (xs : List Bool) (t : Test) (positive : Bool) :=
  Fintype.card {w : Env (Uniform.width xs.length) // check xs t positive w = true}

def difference (xs : List Bool) (t : Test) : ℤ :=
  (total xs t true : ℤ) - total xs t false

theorem valid_gap (xs : List Bool) (h : Good xs) (t : Test) :
    difference xs t = Uniform.gap xs t := by
  have he (p : Bool) : total xs t p = count xs t (endpoint t p) := by
    refine Eq.trans ?_ (Uniform.verified_eq xs t (endpoint t p))
    apply Fintype.card_congr
    exact (Equiv.refl _).subtypeEquiv (fun _ => by simp [check,(accepts_iff xs).mpr h])
  unfold difference
  rw [he,he]
  cases t <;> rfl

theorem invalid_gap (xs : List Bool) (h : ¬Good xs) (t : Test) : difference xs t = -1 := by
  have hn : accepts xs = false := Bool.eq_false_iff.mpr (mt (accepts_iff xs).mp h)
  have no : total xs t true = 0 := by
    apply Fintype.card_eq_zero_iff.mpr
    exact ⟨fun w => by simpa [check,hn] using w.property⟩
  have one : total xs t false = 1 := by
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨⟨fun _ => false,by simp [check,hn]⟩,fun w => ?_⟩
    apply Subtype.ext
    apply funext
    simpa [check,hn] using w.property
  rw [difference,no,one]
  norm_num

theorem all_strings (xs : List Bool) (t : Test) (m : Mode) :
    yes t m xs ↔ compare m (total xs t true) (total xs t false) := by
  have he : compare m (total xs t true) (total xs t false) ↔ compare m (difference xs t) 0 := by
    cases m <;> simp only [compare,difference] <;> omega
  rw [spec,he]
  by_cases h : Good xs
  · rw [valid_gap _ h, and_iff_right h]
  · rw [invalid_gap _ h]
    cases m <;> simp [h,compare]

#print axioms check
#print axioms all_strings

open Stream.Matrix

/-- Equality of two counts and strict comparison of two counts, on the
polynomial-clock tape model. The same two machine descriptions are used
for every input string. -/
def source (m : Mode) (L : List Bool → Prop) : Prop :=
  ∃ a b : Family, ∀ xs, L xs ↔ compare m (a.accepted xs) (b.accepted xs)

theorem reduce (a b : Program) (xs : List Bool) (t : Test) (m : Mode) :
    yes t m (build a b xs) ↔ compare m (a.family.accepted xs) (b.family.accepted xs) := by
  rw [spec,and_iff_right (build_good a b xs)]
  have hs := (comparisons a b).2.2 xs |>.2.2.2 t
  cases m with
  | tie => exact hs.1
  | greater => exact hs.2

/-- Both languages use the same transformation, including when the two
witness machines have different polynomials for their witness lengths.
Target also certifies the degree bounds on all three cover graphs. -/
theorem reductions {m : Mode} {L : List Bool → Prop} (h : source m L) :
    ∃ a b : Program, Poly (Stream.Matrix.limit a b) ∧ Poly (fun n => bitCost (a.family.vertices b.family n)) ∧
      ∀ xs, work a b xs ≤ Stream.Matrix.limit a b xs.length ∧
        (build a b xs).length ≤ bitCost (a.family.vertices b.family xs.length) ∧
        Target (build a b xs) (a.family.vertices b.family xs.length)
          (a.family.accepted xs = b.family.accepted xs)
          (a.family.accepted xs > b.family.accepted xs) ∧
        Good (build a b xs) ∧ ∀ t, L xs ↔ yes t m (build a b xs) := by
  obtain ⟨u,v,eq⟩ := h
  obtain ⟨a,rfl⟩ := Program.realize u
  obtain ⟨b,rfl⟩ := Program.realize v
  obtain ⟨hp,hq,main⟩ := comparisons a b
  exact ⟨a,b,hp,hq,fun xs => ⟨(main xs).1,(main xs).2.1,(main xs).2.2.1,
    build_good a b xs,fun t => (eq xs).trans (reduce a b xs t m).symm⟩⟩

#print axioms reductions

end Study003.Language
