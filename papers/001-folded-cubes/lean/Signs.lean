import HintLowerBound

/-!
# The graph on nonzero words of signs

This proves Lemma 3 of Study 001 using the actual adjacency test on
ternary words. The graph on recursive nodes may have extra edges.
Two different ways to represent the zero sign by a pair of bits let
us realize the sum norm exactly as the number of agreeing bits.
-/

namespace CubeBound.Signs
noncomputable section

/-- None is zero. False and true stand for minus one and plus one. -/
abbrev Digit := Option Bool

def value : Digit → ℤ
  | none => 0
  | some false => -1
  | some true => 1

def Ternary : ℕ → Type
  | 0 => Unit
  | s+1 => Digit × Ternary s

def zero : (s : ℕ) → Ternary s
  | 0 => ()
  | s+1 => (none, zero s)

/-- The sum over coordinates of the absolute value of the two entries' sum. -/
def sumNorm : (s : ℕ) → Ternary s → Ternary s → ℕ
  | 0, _, _ => 0
  | s+1, x, y => (value x.1 + value y.1).natAbs + sumNorm s x.2 y.2

abbrev Vertex (s : ℕ) := {x : Ternary s // x ≠ zero s}

def adjacent (s : ℕ) (x : Vertex s) : Set (Vertex s) :=
  {y | sumNorm s x.val y.val ≤ 1}

/- A nonzero leading digit selects the positive or negative side.
A zero digit uses the middle copy with suffix signs reversed. -/
private def wrap (s : ℕ) : Digit × Option (Nodes s) → Option (More (Nodes s))
  | (some true, i) => some (pos i)
  | (some false, i) => some (neg i)
  | (none, i) => i.map (mid ∘ swapSigns s)

private def unwrap (s : ℕ) : Option (More (Nodes s)) → Digit × Option (Nodes s)
  | none => (none, none)
  | some (.inl i) => (some true, i)
  | some (.inr (.inl i)) => (some false, i)
  | some (.inr (.inr i)) => (none, some (swapSigns s i))

private def prefixEquiv (s : ℕ) : Digit × Option (Nodes s) ≃ Option (More (Nodes s)) where
  toFun := wrap s
  invFun := unwrap s
  left_inv := by
    rintro ⟨(_ | (_ | _)), (_ | i)⟩ <;>
      simp [wrap, unwrap, pos, neg, mid, swap_twice s _]
  right_inv := by
    rintro (_ | (a | (b | i))) <;>
      simp [wrap, unwrap, pos, neg, mid, swap_twice s _]

/-- Every sign word has a unique code, with an extra code for zero. -/
def encoding : (s : ℕ) → Ternary s ≃ Option (Nodes s)
  | 0 => (show Unit ≃ Option Empty from {
      toFun := fun _ => none
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := by
        rintro (_ | i)
        · rfl
        · exact Empty.elim i })
  | s+1 => (Equiv.prodCongr (Equiv.refl Digit) (encoding s)).trans (prefixEquiv s)

private theorem encoding_next (s : ℕ) (x : Ternary (s+1)) :
    encoding (s+1) x = wrap s (x.1, encoding s x.2) := by
  rw [encoding]
  rfl

theorem encoding_zero (s : ℕ) : encoding s (zero s) = none := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [encoding_next, zero]
    simp [ih, wrap]

theorem encoding_none_iff (s : ℕ) (x : Ternary s) :
    encoding s x = none ↔ x = zero s := by
  rw [← encoding_zero s, (encoding s).injective.eq_iff]

private def toVertex (s : ℕ) (i : Nodes s) : Vertex s :=
  ⟨(encoding s).symm (some i), by
    intro h
    have e := (encoding_none_iff s _).mpr h
    rw [Equiv.apply_symm_apply] at e
    contradiction⟩

private theorem toVertex_code (s : ℕ) (i : Nodes s) :
    encoding s (toVertex s i).val = some i :=
  Equiv.apply_symm_apply _ _

/-- The nonzero sign words correspond bijectively to the recursive nodes. -/
def nodeEquiv (s : ℕ) : Nodes s ≃ Vertex s :=
  Equiv.ofBijective (toVertex s) (by
    constructor
    · intro i j h
      have e := congrArg (fun x : Vertex s => encoding s x.val) h
      simp only [toVertex_code, Option.some.injEq] at e
      exact e
    · intro x
      cases h : encoding s x.val with
      | none => exact (x.property ((encoding_none_iff s _).mp h)).elim
      | some i =>
        refine ⟨i, Subtype.ext ((encoding s).injective ?_)⟩
        exact (toVertex_code s i).trans h.symm)

theorem node_code (s : ℕ) (i : Nodes s) :
    encoding s (nodeEquiv s i).val = some i := toVertex_code s i

instance verticesFinite (s : ℕ) : Fintype (Vertex s) :=
  Fintype.ofEquiv _ (nodeEquiv s)

/-- A mixed bit pair gives zero. Otherwise the bit determines the sign. -/
def pairSign (p : PairBit) : Digit :=
  if p.1 = p.2 then some p.1 else none

theorem pairSign_value (p : PairBit) :
    value (pairSign p) = (p.1.toNat : ℤ) + (p.2.toNat : ℤ) - 1 := by
  rcases p with ⟨_ | _, _ | _⟩ <;> decide

def pairSigns {α : Type} : (s : ℕ) → Word α s → Ternary s
  | 0, _ => ()
  | s+1, x => (pairSign x.1, pairSigns s x.2)

private theorem wrap_pairSign (s : ℕ) (p : PairBit) (i : Option (Nodes s)) :
    wrap s (pairSign p, i) = addPair (swapSigns s) p i := by
  rcases p with ⟨_ | _, _ | _⟩ <;> rfl

/-- The label of a paired bit string is the encoding of its actual sign word. -/
theorem label_eq_encoding {α : Type} (s : ℕ) (x : Word α s) :
    label s x = encoding s (pairSigns s x) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [label, pairSigns, encoding_next, ih]
    exact (wrap_pairSign _ _ _).symm

theorem label_none_iff {α : Type} (s : ℕ) (x : Word α s) :
    label s x = none ↔ pairSigns s x = zero s := by
  rw [label_eq_encoding, encoding_none_iff]

private theorem pair_norm_le (p q : PairBit) :
    (value (pairSign p) + value (pairSign q)).natAbs ≤ agrees p q := by
  rcases p with ⟨_ | _, _ | _⟩ <;> rcases q with ⟨_ | _, _ | _⟩ <;> decide

/-- Agreement in at most one bit implies the sign adjacency test. -/
theorem sumNorm_le_same {α : Type} (s : ℕ) (x y : Word α s) :
    sumNorm s (pairSigns s x) (pairSigns s y) ≤ same s x y := by
  induction s with
  | zero => exact le_rfl
  | succ s ih =>
    rw [pairSigns, pairSigns, sumNorm, same]
    exact Nat.add_le_add (pair_norm_le _ _) (ih _ _)

/- Lift a zero digit to 01 on the left and 10 on the right. This makes
the number of agreeing bits exactly the absolute value of the digit sum. -/
private def liftDigit (side : Bool) : Digit → PairBit
  | none => (side, !side)
  | some b => (b, b)

private theorem sign_liftDigit (side : Bool) (x : Digit) :
    pairSign (liftDigit side x) = x := by
  cases side <;> rcases x with _ | (_ | _) <;> rfl

private theorem liftDigit_agrees (x y : Digit) :
    agrees (liftDigit false x) (liftDigit true y) = (value x + value y).natAbs := by
  rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> decide

private def liftWord (side : Bool) : (s : ℕ) → Ternary s → Word Unit s
  | 0, _ => ()
  | s+1, x => (liftDigit side x.1, liftWord side s x.2)

private theorem sign_liftWord (side : Bool) (s : ℕ) (x : Ternary s) :
    pairSigns s (liftWord side s x) = x := by
  induction s with
  | zero => exact Subsingleton.elim (α := Unit) _ _
  | succ s ih =>
    simp only [liftWord, pairSigns, sign_liftDigit, ih, Prod.mk.eta]

private theorem liftWord_same (s : ℕ) (x y : Ternary s) :
    same s (liftWord false s x) (liftWord true s y) = sumNorm s x y := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [liftWord, same, sumNorm, liftDigit_agrees, ih]

/-- Two nonzero sign words are adjacent exactly when some bit strings
with those signs agree in at most one bit. -/
theorem adjacent_iff (s : ℕ) (x y : Vertex s) :
    y ∈ adjacent s x ↔ ∃ a b : Word Unit s,
      pairSigns s a = x.val ∧ pairSigns s b = y.val ∧ same s a b ≤ 1 := by
  constructor
  · intro h
    exact ⟨liftWord false s x.val, liftWord true s y.val,
      sign_liftWord _ _ _, sign_liftWord _ _ _, (liftWord_same s _ _).trans_le h⟩
  · rintro ⟨a, b, ha, hb, h⟩
    change sumNorm s x.val y.val ≤ 1
    rw [← ha, ← hb]
    exact (sumNorm_le_same s a b).trans h

/-- Every edge of the graph in Lemma 3 occurs in the recursive graph. -/
theorem signed_edge (s : ℕ) (i j : Nodes s)
    (h : sumNorm s (nodeEquiv s i).val (nodeEquiv s j).val ≤ 1) :
    j ∈ Hood s i := by
  obtain ⟨a, b, ha, hb, hn⟩ := (adjacent_iff s (nodeEquiv s i) (nodeEquiv s j)).mp h
  apply map_near s hn
  · rw [label_eq_encoding, ha, node_code]
  · rw [label_eq_encoding, hb, node_code]

/-- Relabeling vertices and deleting edges preserve the residual inequality. -/
private theorem relabel_subgraph {α ι κ : Type} [Fintype ι] [Fintype κ]
    {G : ι → Set ι} {H : κ → Set κ} (h : Half α G) (f : ι ≃ κ)
    (incl : ∀ i j, f j ∈ H (f i) → j ∈ G i) : Half α H := by
  intro F X
  have E := h F (fun i => X (f i))
  rw [f.surjective.iUnion_comp X] at E
  refine E.trans (add_le_add (le_of_eq ?_) ?_)
  · exact Equiv.sum_comp f (fun j => F.h (X j))
  rw [← Equiv.sum_comp f (fun j => F.c (X j) (view H X j))]
  apply Finset.sum_le_sum
  intro i _
  apply F.reduce
  intro x hx
  obtain ⟨j,hj,hx⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨k,rfl⟩ := f.surjective j
  exact Set.mem_iUnion₂.mpr ⟨k, incl i k hj, hx⟩

/-- Lemma 3 of Study 001, with precisely the ternary adjacency relation. -/
theorem signed_half (α : Type) (s : ℕ) : Half α (adjacent s) :=
  relabel_subgraph (nodes_half α s) (nodeEquiv s) (signed_edge s)

#print axioms CubeBound.Signs.nodeEquiv
#print axioms CubeBound.Signs.encoding_none_iff
#print axioms CubeBound.Signs.pairSign_value
#print axioms CubeBound.Signs.label_eq_encoding
#print axioms CubeBound.Signs.label_none_iff
#print axioms CubeBound.Signs.sumNorm_le_same
#print axioms CubeBound.Signs.adjacent_iff
#print axioms CubeBound.Signs.signed_edge
#print axioms CubeBound.Signs.signed_half

end
end CubeBound.Signs
