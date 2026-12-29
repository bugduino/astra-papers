import CubeCases021
import Equations021
import Rectangle021
import Mathlib.Data.Fintype.Sigma
open Finset StrictRank
open scoped Classical

/-!
# A tautological DNF and the flattening of its shifted coefficient function

The original terms specify both local labels at one violated test. To give
the family linearly many terms in its declared variable count, split each
term C into C ∧ z and C ∧ ¬z with a fresh bit z for that term. On every
assignment this preserves the number of true terms. A product over all
individual Boolean variables restricts, after fixing the fresh bits, to
a nonnegative row factor times a nonnegative column factor.
-/
namespace DNF021
noncomputable section
variable {I E B : Type} [Fintype I] [Fintype E] [Fintype B]
variable {test : I → E → Bit} {σ : I → Bit}

/-- The local word at a test includes just the incident blocks. -/
abbrev Local (test : I → E → Bit) (B : Type) (i : I) := Word ↥(edge test {i}) B

abbrev Candidate (test : I → E → Bit) (B : Type) :=
  Σ i : I, Local test B i × Local test B i

instance candidateFintype : Fintype (Candidate test B) := by
  unfold Candidate
  infer_instance

/-- A tuple is included exactly when its local equation fails. -/
def terms (test : I → E → Bit) (σ : I → Bit) (B : Type) [Fintype B] :
    Finset (Candidate test B) :=
  univ.filter fun a => dotW a.2.1 a.2.2 ≠ σ a.1

abbrev Term (test : I → E → Bit) (σ : I → Bit) (B : Type) [Fintype B] :=
  ↥(terms test σ B)

/-- A conjunction of literals, one for each individual bit on each of
the two restricted words. -/
def matchesAt (a : Candidate test B) (x y : Word E B) : Prop :=
  ∀ e : ↥(edge test {a.1}), ∀ b : B, x e.val b = a.2.1 e b ∧ y e.val b = a.2.2 e b

omit [Fintype I] [Fintype B] in
private theorem matches_iff (a : Candidate test B) (x y : Word E B) :
    matchesAt a x y ↔
      (subword (edge test {a.1}) x, subword (edge test {a.1}) y) = a.2 := by
  constructor
  · intro h
    exact Prod.ext (funext fun e => funext fun b => (h e b).1)
      (funext fun e => funext fun b => (h e b).2)
  · intro h e b
    exact ⟨congrFun (congrFun (congrArg Prod.fst h) e) b,
      congrFun (congrFun (congrArg Prod.snd h) e) b⟩

theorem candidate_count (test : I → E → Bit) (B : Type) [Fintype B] :
    Fintype.card (Candidate test B) =
      ∑ i, (2 ^ Fintype.card B) ^ (2 * (edge test {i}).card) := by
  unfold Candidate
  rw [Fintype.card_sigma]
  apply sum_congr rfl
  intro i _
  simp only [Fintype.card_prod, Local, Word, Bit, Fintype.card_fun, Fintype.card_coe,
    ZMod.card, two_mul, pow_add]

theorem term_bound (test : I → E → Bit) (σ : I → Bit) (B : Type) [Fintype B] {s : ℕ}
    (deg : ∀ i, (edge test {i}).card ≤ s) :
    Fintype.card (Term test σ B) ≤ Fintype.card I * (2 ^ Fintype.card B)^(2*s) := by
  unfold Term
  rw [Fintype.card_coe]
  apply (card_le_univ _).trans
  rw [candidate_count]
  apply le_trans (b := ∑ _i : I, (2 ^ Fintype.card B)^(2*s))
  · exact sum_le_sum fun i _ =>
      Nat.pow_le_pow_right (by positivity) (Nat.mul_le_mul_left 2 (deg i))
  · simp

/-- A charged test gives one term for each first label paired with the zero
second label. This bounds the enumeration cost in terms of the output. -/
theorem term_lower (test : I → E → Bit) (σ : I → Bit) (B : Type) [Fintype B] (i : I)
    (charged : σ i ≠ 0) :
    (2 ^ Fintype.card B)^(edge test {i}).card ≤ Fintype.card (Term test σ B) := by
  let f : Local test B i → Term test σ B := fun a =>
    ⟨⟨i, a, 0⟩, mem_filter.mpr ⟨mem_univ _, by
      change dotW a 0 ≠ σ i
      simpa [dotW,dotB] using Ne.symm charged⟩⟩
  have inj : Function.Injective f := by
    intro x y he
    have e : (⟨i, x, 0⟩ : Candidate test B) = ⟨i, y, 0⟩ :=
      congrArg Subtype.val he
    exact congrArg Prod.fst (eq_of_heq (Sigma.mk.inj_iff.mp e).2)
  have b := Fintype.card_le_of_injective f inj
  simpa only [Local,Word,Bit,Fintype.card_fun,Fintype.card_coe,ZMod.card] using b

/-- The selected local tuple is unique at each violated index. -/
theorem raw_count (test : I → E → Bit) (σ : I → Bit) (x y : Word E B) :
    (∑ a : Term test σ B, if matchesAt a.val x y then (1:ℝ) else 0) =
      Equations021.M test σ B x y := by
  rw [sum_coe_sort (terms test σ B) (fun a => if matchesAt a x y then (1 : ℝ) else 0)]
  rw [terms, sum_filter, Fintype.sum_sigma]
  simp only [Equations021.M, violations, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
    deficit, Matrix.of_apply, mul_sum]
  apply sum_congr rfl
  intro i _
  let pair := (subword (edge test {i}) x, subword (edge test {i}) y)
  have pick : (∑ a : Local test B i × Local test B i,
        if dotW a.1 a.2 ≠ σ i then
          (if matchesAt (test := test) ⟨i, a⟩ x y then (1:ℝ) else 0) else 0) =
      (if dotW pair.1 pair.2 ≠ σ i then (1:ℝ) else 0) := by
    rw [sum_eq_single pair]
    · simp [matches_iff, pair]
    · intro a _ ha
      have ne : ¬ matchesAt (test := test) ⟨i, a⟩ x y :=
        fun e => ha ((matches_iff _ _ _).mp e).symm
      simp [ne]
    · simp
  rw [pick, chars_expand, sum_singleton, ← subword_dot]
  change (if dotW pair.1 pair.2 ≠ σ i then (1:ℝ) else 0) =
    (2 : ℝ)⁻¹ * (1 - signBit (σ i) * signBit (dotW pair.1 pair.2))
  generalize σ i = a
  generalize dotW pair.1 pair.2 = b
  rcases (show ∀ z : Bit, z = 0 ∨ z = 1 by decide) a with rfl|rfl <;>
    rcases (show ∀ z : Bit, z = 0 ∨ z = 1 by decide) b with rfl|rfl <;> norm_num

/-- The extra variables make the number of terms linear in the variable count.
Each fresh bit occurs in both polarities. -/
abbrev Vars (test : I → E → Bit) (σ : I → Bit) (B : Type) [Fintype B] :=
  (E × B) ⊕ (E × B) ⊕ Term test σ B

abbrev Clause (test : I → E → Bit) (σ : I → Bit) (B : Type) [Fintype B] :=
  Term test σ B × Bit

instance termFintype : Fintype (Term test σ B) := by
  unfold Term
  infer_instance

instance varsFintype : Fintype (Vars test σ B) := by
  unfold Vars
  infer_instance

theorem variable_count (test : I → E → Bit) (σ : I → Bit) (B : Type) [Fintype B] :
    Fintype.card (Vars test σ B) =
      2 * Fintype.card E * Fintype.card B + Fintype.card (Term test σ B) := by
  unfold Vars
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod]
  ring

theorem linear_size (test : I → E → Bit) (σ : I → Bit) (B : Type) [Fintype B] :
    Fintype.card (Clause test σ B) ≤ 2 * Fintype.card (Vars test σ B) := by
  unfold Clause
  rw [variable_count, Fintype.card_prod, show Fintype.card Bit = 2 from ZMod.card 2]
  omega

def left (f : Vars test σ B → Bit) : Word E B :=
  fun e b => f (.inl (e,b))

def right (f : Vars test σ B → Bit) : Word E B :=
  fun e b => f (.inr (.inl (e,b)))

/-- The conjunction for a clause fixes each relevant bit of both words and
one additional literal. -/
def holds (f : Vars test σ B → Bit) (a : Clause test σ B) : Prop :=
  matchesAt a.1.val (left f) (right f) ∧ f (.inr (.inr a.1)) = a.2

/-- Number of satisfied clauses at the assignment f. -/
def count (f : Vars test σ B → Bit) : ℕ := (univ.filter (holds f)).card

/-- For every assignment, the count is exactly the original table value.
There is no contribution depending on the extra bits. -/
theorem count_eq (f : Vars test σ B → Bit) :
    (count f : ℝ) = Equations021.M test σ B (left f) (right f) := by
  unfold count
  rw [← sum_boole, Fintype.sum_prod_type, ← raw_count]
  apply sum_congr rfl
  intro a _
  by_cases h : matchesAt a.val (left f) (right f) <;> simp [holds, h]

theorem tautology (test : I → E → Bit) (σ : I → Bit) (B : Type) [Fintype B]
    (positive : ∀ x y, 0 < Equations021.M test σ B x y) :
    ∀ f : Vars test σ B → Bit, ∃ a : Clause test σ B, holds f a := by
  intro f
  have pos : 0 < (count f : ℝ) := (count_eq f).symm ▸ positive (left f) (right f)
  obtain ⟨a, ha⟩ := card_pos.mp (Nat.cast_pos.mp pos)
  exact ⟨a, (mem_filter.mp ha).2⟩

/-- If there is a charged test attaining the maximum support, enumerating all
candidates costs at most the test count times the square of the raw term count. -/
theorem listing_bound (test : I → E → Bit) (σ : I → Bit) (B : Type) [Fintype B] (i : I)
    (charged : σ i ≠ 0) (deg : ∀ j, (edge test {j}).card ≤ (edge test {i}).card) :
    Fintype.card (Candidate test B) ≤ Fintype.card I * Fintype.card (Term test σ B)^2 := by
  rw [candidate_count]
  apply le_trans (b := ∑ _j : I, Fintype.card (Term test σ B)^2)
  · apply sum_le_sum
    intro j _
    rw [Nat.mul_comm 2, pow_mul]
    exact Nat.pow_le_pow_left
      ((Nat.pow_le_pow_right (by positivity) (deg j)).trans (term_lower test σ B i charged)) _
  · simp

private theorem numeric (m b s : ℕ) (hm : 1 ≤ m) (hs : 1 ≤ s) :
    2*b*b + m*(2^b)^(2*s) ≤ 3*(m*(2^b)^s)^2 := by
  let n := m*(2^b)^s
  have b_le : b ≤ n :=
    (Nat.lt_two_pow_self (n := b)).le.trans
      ((show 2^b ≤ (2^b)^s by
          simpa only [pow_one] using Nat.pow_le_pow_right (by positivity : 0 < 2^b) hs).trans
        (Nat.le_mul_of_pos_left _ hm))
  have small : 2*b*b ≤ 2*n^2 := by
    rw [Nat.mul_assoc, pow_two]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul b_le b_le)
  have large : m*(2^b)^(2*s) ≤ n^2 := by
    unfold n
    rw [Nat.mul_comm 2 s, pow_mul, mul_pow]
    exact Nat.mul_le_mul_right _ (by rw [pow_two]; exact Nat.le_mul_of_pos_left _ hm)
  change _ ≤ 3*n^2
  omega

/-- In the directed cube the block count equals the block length. Its padded
variable count is at most three times the square of the incidence size bound. -/
theorem variable_bound (test : I → E → Bit) (σ : I → Bit) (B : Type) [Fintype B]
    {s : ℕ} (hm : 1 ≤ Fintype.card I) (hs : 1 ≤ s)
    (same : Fintype.card E = Fintype.card B)
    (deg : ∀ i, (edge test {i}).card ≤ s) :
    Fintype.card (Vars test σ B) ≤ 3 * (Fintype.card I * (2 ^ Fintype.card B)^s)^2 := by
  rw [variable_count, same]
  exact (Nat.add_le_add_left (term_bound test σ B deg) _).trans (numeric _ _ _ hm hs)

variable {J : Type} [Fintype J]

/-- An arbitrary sum of products of nonnegative one-bit functions. Scalar
weights are included explicitly. No product-distribution normalization is used. -/
def Tensor (test : I → E → Bit) (σ : I → Bit) (B J : Type) [Fintype B] [Fintype J]
    (ε : ℝ) : Prop :=
  ∃ (η : J → ℝ) (g : J → Vars test σ B → Bit → ℝ),
    (∀ j, 0 ≤ η j) ∧ (∀ j v b, 0 ≤ g j v b) ∧
    ∀ f : Vars test σ B → Bit, (count f : ℝ) - ε =
      ∑ j, η j * ∏ v, g j v (f v)

/-- Fix the fresh bits to zero and flatten across the two original words.
The number of summands is unchanged. -/
theorem flatten {ε : ℝ} (h : Tensor test σ B J ε) :
    ∃ (a b : J → Word E B → ℝ), (∀ j x, 0 ≤ a j x) ∧ (∀ j y, 0 ≤ b j y) ∧
      ∀ x y, Equations021.M test σ B x y - ε = ∑ j, a j x * b j y := by
  obtain ⟨η, g, hn, hg, eq⟩ := h
  let a := fun j (x : Word E B) =>
    η j * ∏ z : E × B, g j (.inl z) (x z.1 z.2)
  let b := fun j (y : Word E B) =>
    (∏ z : E × B, g j (.inr (.inl z)) (y z.1 z.2)) *
      ∏ t : Term test σ B, g j (.inr (.inr t)) 0
  refine ⟨a, b, fun j x => mul_nonneg (hn j) (prod_nonneg fun _ _ => hg j _ _),
    fun j y => mul_nonneg (prod_nonneg fun _ _ => hg j _ _)
      (prod_nonneg fun _ _ => hg j _ _), ?_⟩
  intro x y
  let f : Vars test σ B → Bit := Sum.elim (fun z => x z.1 z.2)
    (Sum.elim (fun z => y z.1 z.2) (fun _ => 0))
  change Equations021.M test σ B (left f) (right f) - ε = _
  rw [← count_eq, eq]
  apply sum_congr rfl
  intro j _
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
  exact (mul_assoc _ _ _).symm

/-- Adding the strictly positive shift supplies an everywhere-positive first
term, with exactly J indexing the residual terms. -/
theorem protected_factor {ε : ℝ} (he : 0 < ε) (h : Tensor test σ B J ε) :
    Protected (Equations021.M test σ B) univ univ J := by
  obtain ⟨a, b, ha, hb, eq⟩ := flatten h
  refine ⟨fun _ => 1, fun _ => ε, a, b, fun _ _ => one_pos, fun _ _ => he, ha, hb, ?_⟩
  intro x _ y _
  rw [one_mul, ← eq, add_sub_cancel]

end
end DNF021


namespace DNF021
noncomputable section
open Cube021 CubeCases021
open scoped Classical
variable {k : ℕ} {B J : Type} [Fintype B] [Fintype J]

abbrev CubeVars (k : ℕ) (B : Type) [Fintype B] := Vars (test (k := k)) charge B
abbrev CubeClause (k : ℕ) (B : Type) [Fintype B] := Clause (test (k := k)) charge B

theorem cube_tautology (k : ℕ) (f : CubeVars k B → Bit) :
    ∃ a : CubeClause k B, holds f a :=
  tautology test charge B Cube021.positive f

theorem cube_size (hk : 1 ≤ k) (hB : Fintype.card B = k*2^k) :
    Fintype.card (CubeClause k B) ≤ 2 * Fintype.card (CubeVars k B) ∧
    Fintype.card (CubeVars k B) ≤ 3 * (N k)^2 := by
  refine ⟨linear_size _ _ _, ?_⟩
  have b := variable_bound (test (k := k)) charge B
    (s := 2*k) (by rw [vertex_card]; exact Nat.one_le_two_pow)
    (by omega) (by rw [edge_card, hB]) (fun i => (degree i).le)
  rw [vertex_card, hB] at b
  exact b

theorem cube_listing (k : ℕ) (B : Type) [Fintype B] :
    Fintype.card (Candidate (test (k := k)) B) ≤
      2^k * Fintype.card (Term (test (k := k)) charge B)^2 := by
  rw [← vertex_card k]
  exact listing_bound _ charge _ 0 (by simp [charge]) (by intro i; rw [degree, degree])

/-- The same explicit DNF works at every strictly positive shift. -/
theorem tensor_lower (hk : 64 ≤ k) (hB : Fintype.card B = k*2^k)
    {ε : ℝ} (he : 0 < ε) (h : Tensor (test (k := k)) charge B J ε) :
    threshold k < Fintype.card J := by
  obtain ⟨a, b, ha, hb, eq⟩ := flatten h
  exact shift_lower hk hB ε he a b ha hb eq

/-- The lower bound beats any fixed power of the padded variable count. -/
theorem tensor_superpoly {a : ℕ} (hk : 65536 * (3*a + 1) ≤ k)
    (hB : Fintype.card B = k*2^k)
    {ε : ℝ} (he : 0 < ε) (h : Tensor (test (k := k)) charge B J ε) :
    Fintype.card (CubeVars k B) ^ a < Fintype.card J := by
  have hn : 3 ≤ N k := by
    unfold N
    have big : 2^2 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (by positivity))
  have small : Fintype.card (CubeVars k B) ≤ (N k)^3 := by
    refine (cube_size (by omega) hB).2.trans ?_
    rw [pow_succ (N k) 2, Nat.mul_comm ((N k)^2)]
    exact Nat.mul_le_mul_right _ hn
  have bound := Nat.pow_le_pow_left small a
  rw [← pow_mul] at bound
  exact lt_of_le_of_lt (bound.trans ((Nat.le_add_right _ _).trans (growth hk)))
    (tensor_lower (by omega) hB he h)

end
end DNF021
