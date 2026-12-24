import Codes
import Mathlib.Algebra.Group.Subgroup.Basic

/-! A local switch inside a full half-rate code. On each set of r
positions the switch is a translation on a closed set of codewords. -/
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {R A : Type} [Fintype R] [Fintype A] [AddCommGroup A] {r : ℕ}

structure LinearHalf (R A : Type) [Fintype R] [AddCommGroup A] (r : ℕ)
    extends HalfCode R A r where
  zero : (0 : R → A) ∈ words
  sub : ∀ {x y}, x ∈ words → y ∈ words → x - y ∈ words

namespace LinearHalf
variable (M : LinearHalf R A r)

omit [Fintype A] in
theorem add {x y} (hx : x ∈ M.words) (hy : y ∈ M.words) : x + y ∈ M.words := by
  simpa using M.sub hx (M.sub M.zero hy)

def fill (S : Finset R) (hs : S.card = r) (x : R → A) : R → A :=
  ((Equiv.ofBijective _ (M.half S hs)).symm (readRows S x)).val

omit [Fintype A] in
theorem fill_mem (S : Finset R) (hs : S.card = r) (x : R → A) :
    M.fill S hs x ∈ M.words :=
  ((Equiv.ofBijective _ (M.half S hs)).symm (readRows S x)).property

omit [Fintype A] in
theorem fill_on (S : Finset R) (hs : S.card = r) (x : R → A) (i : R) (hi : i ∈ S) :
    M.fill S hs x i = x i :=
  congrFun ((Equiv.ofBijective _ (M.half S hs)).apply_symm_apply (readRows S x)) ⟨i,hi⟩

omit [Fintype A] in
theorem eq_on {S : Finset R} (hs : S.card = r) {x y} (hx : x ∈ M.words)
    (hy : y ∈ M.words) (e : ∀ i ∈ S, x i = y i) : x = y := by
  have E := (M.half S hs).1 (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) (funext fun i => e _ i.property)
  exact congrArg Subtype.val E

omit [Fintype A] in
theorem fill_diff {S : Finset R} (hs : S.card = r) {x y : R → A}
    (h : x-y ∈ M.words) : M.fill S hs x - M.fill S hs y = x-y := by
  apply M.eq_on hs (M.sub (M.fill_mem _ _ _) (M.fill_mem _ _ _)) h
  intro i hi
  simp only [Pi.sub_apply,fill_on _ _ hs _ i hi]

end LinearHalf

/-- The budget bounds the number of possible old words in a switching
region. It is independent of the number of tensor copies. -/
structure Switch (M : LinearHalf R A r) (Tag : Type) where
  delta : (R → A) → (R → A)
  near : (R → A) → (R → A) → Prop
  origin : ∀ x, x - delta x ∈ M.words ∧ near x (x - delta x)
  stable : ∀ x z, near x z → ∀ S (hs : Finset.card S = r),
    near x (z + M.fill S hs (delta x))
  translate : ∀ x z u, u ∈ M.words → near x z → near (x+u) (z+u)
  decode : (R → A) → Tag → (R → A)
  cover : ∀ x z, z ∈ M.words → near x z → ∃ t, decode x t = z

end Candidate
