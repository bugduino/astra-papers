import Character021
import Lift021
import Mathlib.Data.Fintype.Sigma

/-!
# A monotone inconsistency test

A coordinate names a test and an assignment of coefficient labels on exactly
its support. An input selects affine equations over the binary field. It is
accepted when these equations have no common solution.

The directed disagreement table counts violations on the full product of word
spaces. No row or column is removed.
-/
namespace Equations021
noncomputable section
open Finset StrictRank
open scoped Classical

variable {I E B : Type} [Fintype I] [Fintype E] [Fintype B]

/-- Each support is indexed once, without any padding of its labels. -/
abbrev Ground (test : I → E → Bit) (B : Type) [Fintype E] :=
  Σ i : I, Word ↥(edge test {i}) B

/-- Package the finite instance once so the three copies of the ground set in
a separator factorization can share it even for nested index types. -/
instance groundFintype {test : I → E → Bit} : Fintype (Ground test B) := by
  unfold Ground
  infer_instance

theorem size_formula (test : I → E → Bit) (B : Type) [Fintype B] :
    Fintype.card (Ground test B) =
      ∑ i, (2 ^ Fintype.card B) ^ (edge test {i}).card := by
  simp only [Ground, Word, Bit, Fintype.card_sigma, Fintype.card_fun,
    Fintype.card_coe, ZMod.card]

theorem size_upper (test : I → E → Bit) (B : Type) [Fintype B] {k : ℕ}
    (hs : ∀ i, (edge test {i}).card ≤ k) :
    Fintype.card (Ground test B) ≤ Fintype.card I * (2 ^ Fintype.card B)^k := by
  rw [size_formula]
  apply le_trans (b := ∑ _i : I, (2 ^ Fintype.card B)^k)
  · exact sum_le_sum fun i _ => Nat.pow_le_pow_right (by positivity) (hs i)
  · simp

theorem size_regular (test : I → E → Bit) (B : Type) [Fintype B] {k : ℕ}
    (hs : ∀ i, (edge test {i}).card = k) :
    Fintype.card (Ground test B) = Fintype.card I * (2 ^ Fintype.card B)^k := by
  simp [size_formula, hs]

variable {test : I → E → Bit}

/-- The coordinate v asks for the dot product on its support to equal the
prescribed right-hand side. -/
def holds (σ : I → Bit) (v : Ground test B) (y : Word E B) : Prop :=
  dotW v.2 (subword (edge test {v.1}) y) = σ v.1

def inconsistent (σ : I → Bit) (S : Finset (Ground test B)) : Prop :=
  ¬ ∃ y : Word E B, ∀ v ∈ S, holds σ v y

omit [Fintype I] in
theorem monotone (σ : I → Bit) {S T : Finset (Ground test B)} (h : S ⊆ T)
    (hs : inconsistent σ S) : inconsistent σ T := by
  rintro ⟨y, hy⟩
  exact hs ⟨y, fun v hv => hy v (h hv)⟩

def row (test : I → E → Bit) (x : Word E B) (i : I) : Ground test B :=
  ⟨i, subword (edge test {i}) x⟩

def chosen (test : I → E → Bit) (x : Word E B) : Finset (Ground test B) :=
  univ.image (row test x)

def satisfied (test : I → E → Bit) (σ : I → Bit) (y : Word E B) : Finset (Ground test B) :=
  univ.filter fun v => holds σ v y

theorem rejects (σ : I → Bit) (y : Word E B) :
    ¬inconsistent σ (satisfied test σ y) :=
  fun h => h ⟨y, fun _ hv => (mem_filter.mp hv).2⟩

/-- The selected row has a single coordinate for each index. -/
theorem chosen_card (test : I → E → Bit) (x : Word E B) :
    (chosen test x).card = Fintype.card I := by
  have inj : Function.Injective (row test x) := fun _ _ h => congrArg Sigma.fst h
  rw [chosen, card_image_of_injective _ inj, card_univ]

/-- The matrix used in the mask argument, with constant twists. -/
abbrev M (test : I → E → Bit) (σ : I → Bit) (B : Type) [Fintype B] :=
  violations (chars test (fun i (_ : Word E B) => σ i)) univ

private theorem delta_eq (test : I → E → Bit) (σ : I → Bit) (x y : Word E B) (i : I) :
    (2 : ℝ)⁻¹ * (1 - chars test (fun j _ => σ j) {i} x y) =
      1 - ind (satisfied test σ y) (row test x i) := by
  rw [chars_expand, sum_singleton]
  have same : holds σ (row test x i) y ↔
      (∑ e ∈ edge test {i}, dotB (x e) (y e)) = σ i := by
    change dotW (subword (edge test {i}) x) (subword (edge test {i}) y) = σ i ↔ _
    rw [subword_dot]
  simp only [ind, satisfied, mem_filter, mem_univ, true_and, same]
  generalize σ i = a
  generalize (∑ e ∈ edge test {i}, dotB (x e) (y e)) = b
  rcases (show ∀ z : Bit, z = 0 ∨ z = 1 by decide) a with rfl|rfl <;>
    rcases (show ∀ z : Bit, z = 0 ∨ z = 1 by decide) b with rfl|rfl <;> norm_num

/-- Equality of the directed incidence count and the real-valued table of
violations. The coordinates on both sides are indexed by the same ground set. -/
theorem incidence (test : I → E → Bit) (σ : I → Bit) (x y : Word E B) :
    M test σ B x y = ∑ v, ind (chosen test x) v * (1 - ind (satisfied test σ y) v) := by
  have inj : Function.Injective (row test x) := fun _ _ h => congrArg Sigma.fst h
  have eq : ∑ v, ind (chosen test x) v * (1 - ind (satisfied test σ y) v) =
      ∑ i, (1 - ind (satisfied test σ y) (row test x i)) := by
    simp only [ind, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter, chosen]
    rw [sum_image (fun _ _ _ _ h => inj h)]
  rw [eq]
  simp only [M, violations, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, deficit,
    Matrix.of_apply, mul_sum]
  exact sum_congr rfl fun i _ => delta_eq _ _ _ _ i

omit [Fintype I] [Fintype E] [Fintype B] in
private theorem binary {G : Type} (S : Finset G) (v : G) : ind S v ∈ Set.Icc (0:ℝ) 1 := by
  unfold ind
  split <;> simp

/-- A nonnegative factorization with one summand per input bit. -/
theorem ordinary (test : I → E → Bit) (σ : I → Bit) (B : Type) [Fintype B] :
    ∃ (a b : Ground test B → Word E B → ℝ),
      (∀ j x, 0 ≤ a j x) ∧ (∀ j y, 0 ≤ b j y) ∧
        ∀ x y, M test σ B x y = ∑ j, a j x * b j y :=
  ⟨fun v x => ind (chosen test x) v, fun v y => 1 - ind (satisfied test σ y) v,
    fun _ _ => (binary _ _).1, fun _ _ => sub_nonneg.mpr (binary _ _).2, incidence test σ⟩

theorem accepts (σ : I → Bit) (x : Word E B) (positive : ∀ y, 0 < M test σ B x y) :
    inconsistent σ (chosen test x) := by
  rintro ⟨y, hy⟩
  have zero : M test σ B x y = 0 := by
    rw [incidence]
    apply sum_eq_zero
    intro v _
    by_cases h : v ∈ chosen test x
    · have h' : v ∈ satisfied test σ y := mem_filter.mpr ⟨mem_univ _, hy v h⟩
      simp [ind, h']
    · simp [ind, h]
  exact (positive y).ne' zero

/-- A violated index on every pair suffices for positivity. -/
theorem positive_of_violated (test : I → E → Bit) (σ : I → Bit) (x y : Word E B)
    (violated : ∃ i, check test (fun j _ => σ j) i x y ≠ 0) : 0 < M test σ B x y := by
  obtain ⟨i, hi⟩ := violated
  simp only [M, violations, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, deficit, chars,
    Matrix.of_apply, sum_singleton]
  apply mul_pos (by norm_num)
  apply sum_pos'
  · intro j _
    unfold signBit
    split <;> norm_num
  · exact ⟨i, mem_univ _, by simp [signBit, hi]⟩

/-- The projection is affine in the unrestricted real variables indexed by Z.
Only inequalities indexed by J are charged. Equalities indexed by K are free. -/
structure LP (G J K Z : Type) where
  A : J → Z → ℝ
  b : J → ℝ
  B : K → Z → ℝ
  r : K → ℝ
  P : G → Z → ℝ
  c : G → ℝ

variable {J K Z : Type} [Fintype J] [Fintype K] [Fintype Z]

/-- At input S, there must exist a feasible point projecting below its
incidence vector exactly when the selected equations are inconsistent. -/
def separates (σ : I → Bit) (lp : LP (Ground test B) J K Z) : Prop :=
  ∀ S : Finset (Ground test B), inconsistent σ S ↔
    ∃ z : Z → ℝ, (∀ j, ∑ i, lp.A j i * z i ≤ lp.b j) ∧
      (∀ k, ∑ i, lp.B k i * z i = lp.r k) ∧
      ∀ v, lp.c v + ∑ i, lp.P v i * z i ≤ ind S v

abbrev Factors (test : I → E → Bit) (B J : Type) :=
  J ⊕ Ground test B ⊕ Ground test B ⊕ Ground test B

theorem factor_count (test : I → E → Bit) (B J : Type) [Fintype B] [Fintype J] :
    Fintype.card (Factors test B J) = Fintype.card J + 3 * Fintype.card (Ground test B) :=
  Lift021.factor_count

/-- A positive column term, constant along the row axis, followed by the
nonnegative terms indexed by A. -/
def Strict (test : I → E → Bit) (σ : I → Bit) (B A : Type) [Fintype B] [Fintype A] : Prop :=
  ∃ (ε : Word E B → ℝ) (a b : A → Word E B → ℝ),
    (∀ y, 0 < ε y) ∧ (∀ j x, 0 ≤ a j x) ∧ (∀ j y, 0 ≤ b j y) ∧
    ∀ x y, M test σ B x y = ε y + ∑ j, a j x * b j y

/-- A monotone separator gives a strictly positive term on the entire product
of word spaces, with three additional nonnegative terms per input coordinate. -/
theorem separator_factor (test : I → E → Bit) (σ : I → Bit)
    (positive : ∀ x y, 0 < M test σ B x y)
    (lp : LP (Ground test B) J K Z) (hlp : separates σ lp) :
    Strict test σ B (Factors test B J) := by
  let U := fun x : Word E B => ind (chosen test x)
  let V := fun y : Word E B => ind (satisfied test σ y)
  have yes (x : Word E B) := (hlp _).mp (accepts σ x (positive x))
  have no (y : Word E B) := mt (hlp _).mpr (rejects (test := test) σ y)
  obtain ⟨ε,a,b,he,ha,hb,h⟩ :=
    Lift021.factor_free lp.A lp.b lp.B lp.r lp.P lp.c U V
      (fun _ _ => binary _ _) (fun _ _ => binary _ _) yes no
  exact ⟨ε, a, b, he, ha, hb, fun x y => (incidence test σ x y).trans (h x y)⟩

/-- Variant stated solely with binary violations. -/
theorem separator_of_violated (test : I → E → Bit) (σ : I → Bit)
    (violated : ∀ x y : Word E B, ∃ i, check test (fun j _ => σ j) i x y ≠ 0)
    (lp : LP (Ground test B) J K Z) (hlp : separates σ lp) :
    Strict test σ B (Factors test B J) :=
  separator_factor test σ (fun x y => positive_of_violated test σ x y (violated x y)) lp hlp

end
end Equations021
