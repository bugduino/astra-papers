import Features021
import Character021
import Groups021
import Mathlib.Data.Fintype.Sum

/-!
# Partition into rectangles with constant local characters

Rows are partitioned by dot products with the labels pinned on the column
side. Columns use the opposite pins and the twists of the active tests.
Even if the pin sets overlap, each side uses only the allowed number
of equations. A consistent rectangle is retained in full, and the other
rectangles contribute the zero matrix.
-/
noncomputable section
namespace Patterns021
open Finset Matrix StrictRank Features021 Groups021
open scoped Classical symmDiff Matrix

variable {E B I J : Type} {u t d H : ℕ} {p δ : ℝ}

section Partition
variable {X A B' : Type} [Fintype A] [Fintype B']

private def fiber (S : Finset X) (f : X → A) (a : A) :=
  S.filter fun x => f x = a

omit [Fintype A] in
private theorem mem_fiber {S : Finset X} {f : X → A} {a : A} {x : X} :
    x ∈ fiber S f a ↔ x ∈ S ∧ f x = a := mem_filter

private theorem sum_fibers (S : Finset X) (f : X → A) (x : X) :
    ∑ a, ind (fiber S f a) x = ind S x := by
  by_cases hx : x ∈ S <;> simp [fiber, ind, hx]

private theorem split_matrix (S T : Finset X) (f : X → A) (g : X → B')
    (D : Matrix X X ℝ) :
    prodM (ind S) (ind T) - mask D (prodM (ind S) (ind T)) =
    ∑ a, ∑ b, (prodM (ind (fiber S f a)) (ind (fiber T g b)) -
      mask D (prodM (ind (fiber S f a)) (ind (fiber T g b)))) := by
  have he : (∑ a, ∑ b, prodM (ind (fiber S f a)) (ind (fiber T g b))) =
      prodM (ind S) (ind T) := by
    ext x y
    simp only [Matrix.sum_apply, prodM, of_apply, ← mul_sum, ← sum_mul, sum_fibers]
  simp only [sum_sub_distrib, ← map_sum, he]

end Partition

section Affine
variable [Fintype E] [Fintype B]

/-- Every coordinate of a pattern is an affine equation. -/
def Affine (f : Word E B → J → Bit) : Prop :=
  ∀ a, ∃ (w : Word E B) (c : Bit), ∀ x, f x a = dotW w x + c

private theorem fiber_mass [Fintype J] (i : Cell E B u d H p δ)
    (f : Word E B → J → Bit) (aff : Affine f) (small : Fintype.card J ≤ u)
    (z : J → Bit) (ne : (fiber (points i) f z).Nonempty) :
    ((points i).card : ℝ) ≤ δ * (fiber (points i) f z).card := by
  choose w c eq using aff
  have ident : fiber (points i) f z =
      solutions (points i) univ w (fun a => z a - c a) := by
    ext x
    simp only [fiber, solutions, mem_filter, mem_univ, forall_const, true_implies]
    apply and_congr_right
    intro _
    rw [funext_iff]
    exact forall_congr' fun a => by rw [eq, ← eq_sub_iff_add_eq]; rfl
  rw [ident] at ne ⊢
  exact cellMass i univ (by rw [card_univ]; exact small) w _ ne

end Affine

section Pattern
variable [Fintype E] [Fintype B] [DecidableEq E]

/-- Position and label of a pin determine a linear test of the opposite word. -/
def pinTest (g : Pin E B d) (x : Word E B) (e : ↥g.1.val) : Bit :=
  dotB (g.2 e) (x e.val)

private theorem pin_affine (g : Pin E B d) : Affine (pinTest g) := by
  intro e
  refine ⟨fun i b => if i = e.val then g.2 e b else 0, 0, ?_⟩
  intro x
  simp [dotW, dotB, pinTest, ite_mul, ← ite_sum_zero]

private def colTest (g : Pin E B d) (tw : I → Word E B → Bit) (J : Finset I)
    (y : Word E B) : ↥g.1.val ⊕ ↥J → Bit :=
  Sum.elim (pinTest g y) (fun a => tw a.val y)

private theorem col_affine (g : Pin E B d) (tw : I → Word E B → Bit) (J : Finset I)
    (aff : ∀ a, ∃ (w : Word E B) (c : Bit), ∀ y, tw a y = dotW w y + c) :
    Affine (colTest g tw J) := by
  rintro (e|a)
  · exact pin_affine g e
  · exact aff a.val

/-- All boundary positions exposed by at least one of the two pin sets. -/
def exposed (a b : Pin E B d) := a.1.val ∪ b.1.val

omit [Fintype E] [Fintype B] in
theorem exposed_card (a b : Pin E B d) : (exposed a b).card ≤ 2*d :=
  (card_union_le _ _).trans (by have := a.1.property; have := b.1.property; omega)

variable [DecidableEq I]

private theorem chars_constant (test : I → E → Bit) (tw : I → Word E B → Bit)
    (i j : Cell E B u d H p δ) (G : Finset (Finset I))
    (inside : ∀ T ∈ G, edge test T ⊆ exposed (pins i) (pins j))
    (x x' y y' : Word E B)
    (hx : x ∈ points i) (hx' : x' ∈ points i)
    (hy : y ∈ points j) (hy' : y' ∈ points j)
    (row : pinTest (pins j) x = pinTest (pins j) x')
    (col : colTest (pins i) tw (G.biUnion id) y =
      colTest (pins i) tw (G.biUnion id) y')
    (T : Finset I) (ht : T ∈ G) :
    chars test tw T x y = chars test tw T x' y' := by
  rw [chars_expand, chars_expand]
  have twist : (∑ a ∈ T, tw a y) = ∑ a ∈ T, tw a y' := by
    apply sum_congr rfl
    intro a ha
    exact congrFun col (Sum.inr ⟨a, mem_biUnion.mpr ⟨T, ht, ha⟩⟩)
  rw [twist]
  congr 2
  apply sum_congr rfl
  intro e he
  rcases mem_union.mp (inside T ht he) with h|h
  · let a : ↥(pins i).1.val := ⟨e, h⟩
    change dotB (x a.val) (y a.val) = dotB (x' a.val) (y' a.val)
    rw [(cellGood i).2.1 x hx a, (cellGood i).2.1 x' hx' a]
    exact congrFun col (Sum.inl a)
  · let a : ↥(pins j).1.val := ⟨e, h⟩
    change dotB (x a.val) (y a.val) = dotB (x' a.val) (y' a.val)
    rw [(cellGood j).2.1 y hy a, (cellGood j).2.1 y' hy' a]
    have comm (a b : B → Bit) : dotB a b = dotB b a := by
      exact sum_congr rfl fun _ _ => mul_comm _ _
    rw [comm (x a.val), comm (x' a.val)]
    exact congrFun row a

end Pattern

section Transfer
variable [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq I]

/-- It suffices to check a rectangle property only for the consistent
rectangles whose sides have the required relative sizes. -/
def Compatible (test : I → E → Bit) (tw : I → Word E B → Bit)
    (i j : Cell E B u d H p δ) (G : Finset (Finset I))
    (Q : Matrix (Word E B) (Word E B) ℝ → Prop) : Prop :=
  ∀ A D : Finset (Word E B), A.Nonempty → D.Nonempty →
    A ⊆ points i → D ⊆ points j →
    ((points i).card : ℝ) ≤ δ * A.card →
    ((points j).card : ℝ) ≤ δ * D.card →
    (∀ x ∈ A, ∀ y ∈ D, ∀ T ∈ G, chars test tw T x y = 1) →
    Q (prodM (ind A) (ind D))

private theorem piece (test : I → E → Bit) (tw : I → Word E B → Bit)
    (i j : Cell E B u d H p δ) (G : Finset (Finset I))
    (closed : ∀ S ∈ G, ∀ T ∈ G, S ∆ T ∈ G)
    (inside : ∀ T ∈ G, edge test T ⊆ exposed (pins i) (pins j))
    (Q : Matrix (Word E B) (Word E B) ℝ → Prop) (zero : Q 0)
    (rect : Compatible test tw i j G Q)
    (A D : Finset (Word E B))
    (asub : A ⊆ points i) (dsub : D ⊆ points j)
    (massA : A.Nonempty → ((points i).card : ℝ) ≤ δ * A.card)
    (massD : D.Nonempty → ((points j).card : ℝ) ≤ δ * D.card)
    (row : ∀ x ∈ A, ∀ x' ∈ A, pinTest (pins j) x = pinTest (pins j) x')
    (col : ∀ y ∈ D, ∀ y' ∈ D,
      colTest (pins i) tw (G.biUnion id) y = colTest (pins i) tw (G.biUnion id) y') :
    Q (prodM (ind A) (ind D) -
      mask (discard (chars test tw) G) (prodM (ind A) (ind D))) := by
  let L := discard (chars test tw) G
  let V := prodM (ind A) (ind D)
  have he (x y : Word E B) : L x y =
      if ∀ W ∈ G, chars test tw W x y = 1 then 0 else 1 :=
    discard_eq _ (chars_mul test tw) _ closed _ _
  change Q (V - mask L V)
  by_cases ok : ∃ x ∈ A, ∃ y ∈ D, ∀ W ∈ G, chars test tw W x y = 1
  · obtain ⟨x, hx, y, hy, consistent⟩ := ok
    have allGood : ∀ x' ∈ A, ∀ y' ∈ D, ∀ W ∈ G, chars test tw W x' y' = 1 := by
      intro x' hx' y' hy' W hw
      rw [chars_constant test tw i j G inside x' x y' y
        (asub hx') (asub hx) (dsub hy') (dsub hy)
        (row x' hx' x hx) (col y' hy' y hy) W hw]
      exact consistent W hw
    have vanish : mask L V = 0 := by
      ext a b
      change L a b * (ind A a * ind D b) = 0
      by_cases ha : a ∈ A
      · by_cases hb : b ∈ D
        · rw [he, if_pos (allGood a ha b hb), zero_mul]
        · simp [ind, hb]
      · simp [ind, ha]
    rw [vanish, sub_zero]
    exact rect A D ⟨x, hx⟩ ⟨y, hy⟩ asub dsub
      (massA ⟨x, hx⟩) (massD ⟨y, hy⟩) allGood
  · have full : mask L V = V := by
      ext a b
      change L a b * (ind A a * ind D b) = ind A a * ind D b
      by_cases ha : a ∈ A
      · by_cases hb : b ∈ D
        · rw [he, if_neg (fun c => ok ⟨a, ha, b, hb, c⟩), one_mul]
        · simp [ind, hb]
      · simp [ind, ha]
    rw [full, sub_self]
    exact zero

/-- Transfer a property closed under finite sums from the consistent pieces
to the entire rectangle after removal by the group average. -/
theorem lift (test : I → E → Bit) (tw : I → Word E B → Bit)
    (aff : ∀ a, ∃ (w : Word E B) (c : Bit), ∀ y, tw a y = dotW w y + c)
    (i j : Cell E B u d H p δ) (G : Finset (Finset I))
    (closed : ∀ S ∈ G, ∀ T ∈ G, S ∆ T ∈ G)
    (inside : ∀ T ∈ G, edge test T ⊆ exposed (pins i) (pins j))
    (budget : d + (G.biUnion id).card ≤ u)
    (Q : Matrix (Word E B) (Word E B) ℝ → Prop)
    (zero : Q 0)
    (sums : ∀ {A : Type} [Fintype A] (T : A → Matrix (Word E B) (Word E B) ℝ),
      (∀ a, Q (T a)) → Q (∑ a, T a))
    (rect : Compatible test tw i j G Q) :
    Q (prodM (ind (points i)) (ind (points j)) -
      mask (discard (chars test tw) G) (prodM (ind (points i)) (ind (points j)))) := by
  let U := G.biUnion id
  let f := pinTest (pins j)
  let g := colTest (pins i) tw U
  have sm : Fintype.card ↥(pins j).1.val ≤ u := by
    rw [Fintype.card_coe]
    exact (pins j).1.property.trans (by omega)
  have sn : Fintype.card (↥(pins i).1.val ⊕ ↥U) ≤ u := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    exact le_trans (Nat.add_le_add_right (pins i).1.property _) budget
  rw [split_matrix (points i) (points j) f g]
  apply sums
  intro a
  apply sums
  intro b
  apply piece test tw i j G closed inside Q zero rect
  · exact fun _ hx => (mem_fiber.mp hx).1
  · exact fun _ hx => (mem_fiber.mp hx).1
  · exact fiber_mass i f (pin_affine _) sm a
  · exact fiber_mass j g (col_affine _ _ _ aff) sn b
  · intro x hx x' hx'
    exact (mem_fiber.mp hx).2.trans (mem_fiber.mp hx').2.symm
  · intro y hy y' hy'
    exact (mem_fiber.mp hy).2.trans (mem_fiber.mp hy').2.symm

end Transfer

section Local
variable [Fintype E] [Fintype B] [Fintype I] [DecidableEq E] [DecidableEq I]

/-- The mask shared by every pair of cells with the same pins. -/
def bad (test : I → E → Bit) (tw : I → Word E B → Bit) (t : ℕ)
    (a b : Pin E B d) : Matrix (Word E B) (Word E B) ℝ :=
  discard (chars test tw) (localGroup (edge test) t (exposed a b))

/-- The local positivity condition from the rectangle lemma, assuming closure
and the union bound for the local group. -/
theorem localPays (test : I → E → Bit) (tw : I → Word E B → Bit)
    (aff : ∀ a, ∃ (w : Word E B) (c : Bit), ∀ y, tw a y = dotW w y + c)
    (t : ℕ) (i j : Cell E B (4*d) d H p δ)
    (R Y : Matrix (Word E B) (Word E B) ℝ) (q : ℝ) (hq : 0 ≤ q)
    (closed : let G := localGroup (edge test) t (exposed (pins i) (pins j))
              ∀ S ∈ G, ∀ T ∈ G, S ∆ T ∈ G)
    (small : ((localGroup (edge test) t (exposed (pins i) (pins j))).biUnion id).card ≤ 2*d)
    (rect : Compatible test tw i j
      (localGroup (edge test) t (exposed (pins i) (pins j))) (pays R Y q)) :
    pays R Y q (prodM (ind (points i)) (ind (points j)) -
      mask (bad test tw t (pins i) (pins j)) (prodM (ind (points i)) (ind (points j)))) := by
  refine lift test tw aff i j _ closed (fun T ht => ((mem_local T).mp ht).2)
    (by omega) (pays R Y q) ?_ ?_ rect
  · intro x y
    simp
  · intro A inst T prop
    exact pays_sum R Y T hq prop

/-- The form taking only the expansion window and the remaining analytic bound. -/
theorem paysWindow (test : I → E → Bit) (tw : I → Word E B → Bit)
    (aff : ∀ a, ∃ (w : Word E B) (c : Bit), ∀ y, tw a y = dotW w y + c)
    {h₀ : ℕ} (h : Expansion (edge test) t d h₀) (ht : 2*d ≤ t)
    (i j : Cell E B (4*d) d H p δ)
    (R Y : Matrix (Word E B) (Word E B) ℝ) (q : ℝ) (hq : 0 ≤ q)
    (rect : Compatible test tw i j
      (localGroup (edge test) t (exposed (pins i) (pins j))) (pays R Y q)) :
    pays R Y q (prodM (ind (points i)) (ind (points j)) -
      mask (bad test tw t (pins i) (pins j)) (prodM (ind (points i)) (ind (points j)))) := by
  have cap := exposed_card (pins i) (pins j)
  exact localPays test tw aff t i j R Y q hq (local_closed (edge_xor test) h ht cap)
    (local_union (edge_empty test) (edge_xor test) h ht cap) rect
end Local
end Patterns021
