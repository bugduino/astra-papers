import MatrixTest

/-!
Input is binary: unary vertex count, delimiter, row-major strict relation,
and two one-hot endpoint vectors. The same witness width applies to both
test types and both signs. The verifier takes just the input word, the
test, the endpoint bit and a string of the prescribed length.
-/
namespace Study003.Uniform
open Representation Orders Gates Tape

variable {n : ℕ}

def edge (xs : List Bool) (i j : Fin n) : Bool :=
  xs[n+1+(j.val + n*i.val)]?.getD false

def marked (xs : List Bool) (b : Bool) (i : Fin n) : Bool :=
  xs[n+1+(n*n + (if b then n+i.val else i.val))]?.getD false

def before (xs : List Bool) (b : Bool) (i j : Fin n) : Bool :=
  edge xs i j || (marked xs b i && marked xs (!b) j)

/-- Vertex zero is the new leaf. The old vertices shift up one. -/
def below (xs : List Bool) (b : Bool) : Fin (n+1) → Fin (n+1) → Bool
  | ⟨0,_⟩,⟨j+1,h⟩ => marked xs b (⟨j,Nat.lt_of_succ_lt_succ h⟩ : Fin n)
  | ⟨i+1,g⟩,⟨j+1,h⟩ =>
    edge xs (⟨i,Nat.lt_of_succ_lt_succ g⟩ : Fin n) ⟨j,Nat.lt_of_succ_lt_succ h⟩
  | _,⟨0,_⟩ => false

inductive Test where
  | leaf
  | order

def width (l : ℕ) := (l+1)*(l+1)

theorem width_poly : Poly width :=
  (Poly.id.add (.const 1)).mul (Poly.id.add (.const 1))

def verify (xs : List Bool) (t : Test) (b : Bool) (w : Env (width xs.length)) : Bool :=
  let n := orderSize xs
  match t with
  | .leaf => MatrixTest.accept (below (n:=n) xs b) w
  | .order => MatrixTest.accept (before (n:=n) xs b) w

def count (xs : List Bool) (t : Test) (b : Bool) :=
  Fintype.card {w : Env (width xs.length) // verify xs t b w = true}

theorem orderSize_le (xs : List Bool) : orderSize xs ≤ xs.length :=
  (List.takeWhile_sublist id).length_le

theorem edge_read (xs : List Bool) (h : orderSize xs = n) (i j : Fin n) :
    edge xs i j = Representation.read (n:=n) xs (.inl (i,j)) := by
  rw [Representation.read,h,List.getElem?_drop]
  rfl

theorem marked_read (xs : List Bool) (h : orderSize xs = n) (i : Fin n) (b : Bool) :
    marked xs b i = Representation.read xs (mark b i) := by
  rw [Representation.read,h,List.getElem?_drop]
  cases b <;> rfl

variable {A B : Type} [Fintype A] [Fintype B]

/-- Every numbering of the vertices is allowed. -/
def Describes (xs : List Bool) (R : A → A → Prop) (z : Bool → A) : Prop :=
  orderSize xs = Fintype.card A ∧ ∃ e : A ≃ Fin (Fintype.card A),
    (∀ i j, edge xs (e i) (e j) = true ↔ R i j) ∧
    (∀ b i, marked xs b (e i) = true ↔ i = z b)

theorem describes_encode (R : A → A → Prop) (z : Bool → A) :
    Describes (encode R z) R z := by
  obtain ⟨hs,hr,hm⟩ := roundtrip R z
  exact ⟨hs,Fintype.equivFin A,fun i j => by rw [edge_read _ hs,hr],
    fun b i => by rw [marked_read _ hs,hm]⟩

theorem transport (R : A → A → Prop) (T : B → B → Prop) (e : A ≃ B)
    (h : ∀ i j, T (e i) (e j) ↔ R i j) (n : ℕ) :
    Fintype.card (Ext T n) = Fintype.card (Ext R n) := by
  apply Fintype.card_congr
  refine ⟨fun f => ⟨e.trans f.val,fun i j r => f.2 _ _ ((h i j).mpr r)⟩,
    fun g => ⟨e.symm.trans g.val,?_⟩,?_,?_⟩
  · intro i j r
    apply g.2
    rw [← h]
    simpa using r
  · intro f
    apply Subtype.ext
    ext x
    simp
  · intro f
    apply Subtype.ext
    ext x
    simp

variable {xs : List Bool} {R : A → A → Prop} {z : Bool → A}

theorem counts (h : Describes xs R z) (b : Bool) :
    count xs .leaf b = Fintype.card (Ext (leaf R (z b)) (Fintype.card A + 1)) ∧
    count xs .order b = beforeCount R (z b) (z (!b)) := by
  obtain ⟨hs,e,hr,hm⟩ := h
  have hn := orderSize_le xs
  rw [hs] at hn
  have h₁ : (orderSize xs + 1)*(orderSize xs + 1) ≤ width xs.length :=
    Nat.mul_le_mul (Nat.succ_le_succ (orderSize_le xs)) (Nat.succ_le_succ (orderSize_le xs))
  have h₂ : orderSize xs * orderSize xs ≤ width xs.length :=
    Nat.mul_le_mul (by omega) (by omega)
  constructor
  · refine (MatrixTest.count (below xs b) h₁).trans ?_
    rw [hs]
    apply transport _ _ ((Equiv.optionCongr e).trans (finSuccEquiv _).symm)
    rintro (_|i) (_|j) <;> simp only [Equiv.trans_apply,Equiv.optionCongr_apply,
      Option.map_none,Option.map_some,finSuccEquiv_symm_none,finSuccEquiv_symm_some,leaf]
    · exact iff_of_false (by change false = true → False; decide) id
    · exact (hm b j).trans eq_comm
    · exact iff_of_false (by change false = true → False; decide) id
    · exact hr i j
  · refine (MatrixTest.count (before xs b) h₂).trans ?_
    rw [hs,← required_count]
    apply transport _ _ e
    intro i j
    simp only [before,Bool.or_eq_true,Bool.and_eq_true,hr,hm,requireBefore]

def gap (xs : List Bool) (t : Test) : ℤ :=
  match t with
  | .leaf => (count xs .leaf true : ℤ) - count xs .leaf false
  | .order => (count xs .order false : ℤ) - count xs .order true

theorem membership (h : Describes xs R z) (ne : z false ≠ z true)
    (he : Nonempty (Ext R (Fintype.card A))) :
    let num := fun b => Fintype.card (Ext (leaf R (z b)) (Fintype.card A + 1))
    (num true = num false ↔ gap xs .leaf = 0) ∧
    (num true > num false ↔ gap xs .leaf > 0) ∧
    (prob R (z false) (z true) = 1/2 ↔ gap xs .order = 0) ∧
    (prob R (z false) (z true) > 1/2 ↔ gap xs .order > 0) := by
  obtain ⟨t,u⟩ := probability_tests R ne he
  dsimp only
  rw [gap,gap,(counts h true).1,(counts h false).1,(counts h true).2,(counts h false).2,t,u]
  simp only [sub_eq_zero,gt_iff_lt,sub_pos,Bool.not_false,Bool.not_true]
  norm_cast

#print axioms verify
#print axioms counts
#print axioms membership
end Study003.Uniform
