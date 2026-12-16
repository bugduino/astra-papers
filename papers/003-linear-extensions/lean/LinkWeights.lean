import Link
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Study 003, Sections 5–6. After the path and each auxiliary orientation
have been summed, evaluate the remaining sum over variable assignments.
A block has one common cutoff pair and distinct auxiliary slots per clause.
The theorem for a family of blocks allows arbitrary variable sharing.
The construction of a graph and the integration step are outside this model.
-/

namespace Study003.Link
noncomputable section
open scoped Classical

variable {ι : Type}

/-- An occurrence chooses its variable and polarity. All occurrences of a
variable use the same coordinates and the same orientation. -/
structure Atom (ι : Type) where
  var : ι
  positive : Bool

def Atom.lit (x : Atom ι) (T : ι → Pair) (σ : ι → Bool) : Literal :=
  ⟨T x.var, σ x.var, x.positive⟩

def Atom.read (x : Atom ι) (σ : ι → Bool) : Bool :=
  if x.positive then σ x.var else !σ x.var

def Atom.neg (x : Atom ι) : Atom ι := ⟨x.var, !x.positive⟩

theorem Atom.neg_read (x : Atom ι) (σ : ι → Bool) : x.neg.read σ = !x.read σ := by
  obtain ⟨i,p⟩ := x
  cases p <;> simp [Atom.neg, Atom.read]

def Atom.C (x : Atom ι) (T : ι → Pair) (A : Pair) (r : ℝ) : ℝ :=
  base A.x (T x.var).x (T x.var).y r

def Fits (r q : ℝ) (A : Pair) : Prop := Good A ∧ Straddles A r q

theorem C_pos {r q : ℝ} {T : ι → Pair} {A : Pair} {x : Atom ι}
    (hA : Fits r q A) (hx : Fits r q (T x.var)) : 0 < x.C T A r :=
  base_pos _ _ _ _ hA.1.1 hx.1.1 (hx.1.1.trans hx.1.2.1) (hA.1.1.trans hA.2.1)

private theorem left_col {r q : ℝ} {T : ι → Pair} {A : Pair} {x : Atom ι}
    (σ : ι → Bool) (hrq : r < q) (hA : Fits r q A) (hx : Fits r q (T x.var)) :
    literalValue A r q false (x.lit T σ) = x.C T A r * q := by
  rw [literal_eval false hA.2 hrq hx.2]
  cases (x.lit T σ).truth <;> rfl

private theorem right_col {r q : ℝ} {T : ι → Pair} {A : Pair} {x : Atom ι}
    (σ : ι → Bool) (hrq : r < q) (hA : Fits r q A) (hx : Fits r q (T x.var)) :
    literalValue A r q true (x.lit T σ) = right r q (x.C T A r) (x.read σ) := by
  rw [literal_eval true hA.2 hrq hx.2]
  rfl

private theorem one_clause {r q : ℝ} {T : ι → Pair} {A : Pair} {x : Atom ι}
    (σ : ι → Bool) (hrq : r < q) (hA : Fits r q A) (hx : Fits r q (T x.var)) :
    clauseDifference A r q [x.lit T σ] = clause1 r q (x.C T A r) (x.read σ) := by
  simp only [clauseDifference, clauseProduct, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, left_col σ hrq hA hx, right_col σ hrq hA hx, clause1]

private theorem two_clause {r q : ℝ} {T : ι → Pair} {A : Pair} {x y : Atom ι}
    (σ : ι → Bool) (hrq : r < q) (hA : Fits r q A) (hx : Fits r q (T x.var))
    (hy : Fits r q (T y.var)) :
    clauseDifference A r q [x.lit T σ,y.lit T σ] =
      clause2 r q (x.C T A r) (y.C T A r) (x.read σ) (y.read σ) := by
  simp only [clauseDifference, clauseProduct, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, left_col σ hrq hA hx, right_col σ hrq hA hx,
    left_col σ hrq hA hy, right_col σ hrq hA hy, clause2]

private theorem three_clause {r q : ℝ} {T : ι → Pair} {A : Pair} {x y z : Atom ι}
    (σ : ι → Bool) (hrq : r < q) (hA : Fits r q A) (hx : Fits r q (T x.var))
    (hy : Fits r q (T y.var)) (hz : Fits r q (T z.var)) :
    clauseDifference A r q [x.lit T σ,y.lit T σ,z.lit T σ] =
      clause3 r q (x.C T A r) (y.C T A r) (z.C T A r)
        (x.read σ) (y.read σ) (z.read σ) := by
  simp only [clauseDifference, clauseProduct, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, left_col σ hrq hA hx, right_col σ hrq hA hx,
    left_col σ hrq hA hy, right_col σ hrq hA hy, left_col σ hrq hA hz,
    right_col σ hrq hA hz, clause3, mul_assoc]

inductive Row (ι : Type) where
  | one (A : Pair) (x : Atom ι)
  | two (A B : Pair) (x y : Atom ι)
  | three (A B C D : Pair) (x y z : Atom ι)

def Row.fits (T : ι → Pair) (r q : ℝ) : Row ι → Prop
  | .one A x => Fits r q A ∧ Fits r q (T x.var)
  | .two A B x y => Fits r q A ∧ Fits r q B ∧ Fits r q (T x.var) ∧ Fits r q (T y.var)
  | .three A B C D x y z =>
    Fits r q A ∧ Fits r q B ∧ Fits r q C ∧ Fits r q D ∧
    Fits r q (T x.var) ∧ Fits r q (T y.var) ∧ Fits r q (T z.var)

def Row.holds (σ : ι → Bool) : Row ι → Prop
  | .one _ x => (x.read σ).toNat = 1
  | .two _ _ x y => (x.read σ).toNat + (y.read σ).toNat = 1
  | .three _ _ _ _ x y z =>
    (x.read σ).toNat + (y.read σ).toNat + (z.read σ).toNat = 1

/-- Each exclusion flips both of its signed literals. -/
def Row.value (T : ι → Pair) (σ : ι → Bool) (r q : ℝ) : Row ι → ℝ
  | .one A x => clauseDifference A r q [x.lit T σ]
  | .two A B x y =>
    clauseDifference A r q [x.lit T σ,y.lit T σ] *
    clauseDifference B r q [x.neg.lit T σ,y.neg.lit T σ]
  | .three A B C D x y z =>
    clauseDifference A r q [x.lit T σ,y.lit T σ,z.lit T σ] *
    clauseDifference B r q [x.neg.lit T σ,y.neg.lit T σ] *
    clauseDifference C r q [x.neg.lit T σ,z.neg.lit T σ] *
    clauseDifference D r q [y.neg.lit T σ,z.neg.lit T σ]

/-- Depends on the sorted coordinates, with no assignment argument. -/
def Row.weight (T : ι → Pair) (r q : ℝ) : Row ι → ℝ
  | .one A x => x.C T A r * (q-r)
  | .two A B x y =>
    x.C T A r * y.C T A r * x.C T B r * y.C T B r * q^2 * (q-r)^2
  | .three A B C D x y z =>
    tripleWeight r q (x.C T A r) (y.C T A r) (z.C T A r)
      (x.C T B r) (y.C T B r) (x.C T C r) (z.C T C r) (y.C T D r) (z.C T D r)

theorem Row.reverse (T : ι → Pair) (σ : ι → Bool) {r q : ℝ} (h : q ≤ r) (b : Row ι) :
    b.value T σ r q = 0 := by
  cases b <;> simp only [Row.value, reversed_clause _ _ h, zero_mul]

theorem Row.eval {T : ι → Pair} (σ : ι → Bool) {r q : ℝ} {b : Row ι} (h : r < q)
    (hb : b.fits T r q) : b.value T σ r q = if b.holds σ then b.weight T r q else 0 := by
  cases b with
  | one A x =>
    obtain ⟨ha,hx⟩ := hb
    rw [Row.value, one_clause σ h ha hx, list_one]
    split <;> rename_i hh <;> simp only [Row.holds, Row.weight, hh, if_true, if_false, Atom.C, Atom.neg]
  | two A B x y =>
    obtain ⟨ha,hb,hx,hy⟩ := hb
    rw [Row.value, two_clause σ h ha hx hy, two_clause (x := x.neg) (y := y.neg) σ h hb hx hy,
      Atom.neg_read, Atom.neg_read, list_two]
    split <;> rename_i hh <;> simp only [Row.holds, Row.weight, hh, if_true, if_false, Atom.C, Atom.neg]
  | three A B C D x y z =>
    obtain ⟨ha,hb,hc,hd,hx,hy,hz⟩ := hb
    rw [Row.value, three_clause σ h ha hx hy hz, two_clause (x := x.neg) (y := y.neg) σ h hb hx hy,
      two_clause (x := x.neg) (y := z.neg) σ h hc hx hz, two_clause (x := y.neg) (y := z.neg) σ h hd hy hz,
      Atom.neg_read, Atom.neg_read, Atom.neg_read, list_three]
    split <;> rename_i hh <;> simp only [Row.holds, Row.weight, hh, if_true, if_false, Atom.C, Atom.neg]

theorem Row.weight_pos {T : ι → Pair} {r q : ℝ} {b : Row ι} (h : r < q)
    (hb : b.fits T r q) : 0 < b.weight T r q := by
  cases b with
  | one A x =>
    obtain ⟨ha,hx⟩ := hb
    exact singleWeight_pos _ _ _ h (C_pos ha hx)
  | two A B x y =>
    obtain ⟨ha,hb,hx,hy⟩ := hb
    exact doubleWeight_pos _ _ _ _ _ _ (ha.1.1.trans ha.2.1) h
      (C_pos ha hx) (C_pos ha hy) (C_pos hb hx) (C_pos hb hy)
  | three A B C D x y z =>
    obtain ⟨ha,hb,hc,hd,hx,hy,hz⟩ := hb
    exact tripleWeight_pos _ _ _ _ _ _ _ _ _ _ _ (ha.1.1.trans ha.2.1) h
      (C_pos ha hx) (C_pos ha hy) (C_pos ha hz) (C_pos hb hx) (C_pos hb hy)
      (C_pos hc hx) (C_pos hc hz) (C_pos hd hy) (C_pos hd hz)

/-! ## A family of lists with independent cutoffs -/

structure Block (ι : Type) where
  r : ℝ
  q : ℝ
  row : Row ι

def Block.admissible (T : ι → Pair) (b : Block ι) : Prop :=
  b.r < b.q → b.row.fits T b.r b.q

def Block.value (T : ι → Pair) (σ : ι → Bool) (b : Block ι) : ℝ :=
  b.row.value T σ b.r b.q

/-- If the cutoffs are reversed, set even the prescribed valid weight to zero. -/
def Block.weight (T : ι → Pair) (b : Block ι) : ℝ :=
  if b.r < b.q then b.row.weight T b.r b.q else 0

theorem Block.eval {T : ι → Pair} (σ : ι → Bool) {b : Block ι}
    (h : b.admissible T) :
    b.value T σ = if b.row.holds σ then b.weight T else 0 := by
  rw [Block.value, Block.weight]
  by_cases hr : b.r < b.q
  · rw [if_pos hr, Row.eval σ hr (h hr)]
  · rw [if_neg hr, Row.reverse T σ (le_of_not_gt hr), ite_self]

theorem Block.weight_sign {T : ι → Pair} {b : Block ι} (h : b.admissible T) :
    0 ≤ b.weight T ∧ (0 < b.weight T ↔ b.r < b.q) := by
  rw [Block.weight]
  by_cases hr : b.r < b.q
  · rw [if_pos hr]
    have hp := Row.weight_pos hr (h hr)
    exact ⟨hp.le, iff_of_true hp hr⟩
  · simp [hr]

theorem family_eval {T : ι → Pair} (σ : ι → Bool) {bs : List (Block ι)}
    (h : ∀ b ∈ bs, b.admissible T) :
    (bs.map (Block.value T σ)).prod =
      if ∀ b ∈ bs, b.row.holds σ then (bs.map (Block.weight T)).prod else 0 := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨hb,hr⟩ := List.forall_mem_cons.mp h
    simp only [List.map_cons, List.prod_cons, Block.eval σ hb, ih hr, List.forall_mem_cons]
    by_cases h₁ : b.row.holds σ <;> by_cases h₂ : ∀ a ∈ bs, a.row.holds σ <;>
      simp [h₁,h₂]

theorem family_sign {T : ι → Pair} {bs : List (Block ι)}
    (h : ∀ b ∈ bs, b.admissible T) :
    0 ≤ (bs.map (Block.weight T)).prod ∧
      (0 < (bs.map (Block.weight T)).prod ↔ ∀ b ∈ bs, b.r < b.q) := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨hb,hr⟩ := List.forall_mem_cons.mp h
    obtain ⟨h₁,e₁⟩ := Block.weight_sign hb
    obtain ⟨h₂,e₂⟩ := ih hr
    simp only [List.map_cons, List.prod_cons, List.forall_mem_cons, ← e₁, ← e₂]
    exact ⟨mul_nonneg h₁ h₂, fun p =>
      ⟨pos_of_mul_pos_left p h₂, pos_of_mul_pos_right p h₁⟩, fun p => mul_pos p.1 p.2⟩

/-- The gap of the normalized rows, with s the designated variable. -/
def gap [Fintype ι] (s : ι) (bs : List (Block ι)) : ℝ :=
  ∑ σ : ι → Bool, if ∀ b ∈ bs, b.row.holds σ then polarity (σ s) else 0

/-- Conditional pointwise identity after summing each clause auxiliary.

The amplitude M is independent of the variable bits. If M is nonzero,
a caller must supply the inequalities forced by the path for every list
with correctly ordered cutoffs. The statement includes the cases of no
satisfying assignment and of exact cancellation between the two signs. -/
theorem signed_family [Fintype ι] {T : ι → Pair} (s : ι) {bs : List (Block ι)}
    {M : ℝ} (h : M ≠ 0 → ∀ b ∈ bs, b.admissible T) :
    (∑ σ : ι → Bool, polarity (σ s) * M * (bs.map (Block.value T σ)).prod) =
      (M * (bs.map (Block.weight T)).prod) * gap s bs := by
  by_cases hm : M = 0
  · simp [hm]
  rw [gap, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro σ _
  rw [family_eval σ (h hm)]
  by_cases hp : ∀ b ∈ bs, b.row.holds σ
  · rw [if_pos hp, if_pos hp]
    ring
  · rw [if_neg hp, if_neg hp, mul_zero, mul_zero]

/-- Gives the sign and exact vanishing criterion for the prescribed factor
of the signed count. No satisfying assignment needs to exist. -/
theorem factor_sign {T : ι → Pair} {bs : List (Block ι)}
    {M : ℝ} (hm : 0 ≤ M) (h : M ≠ 0 → ∀ b ∈ bs, b.admissible T) :
    0 ≤ M * (bs.map (Block.weight T)).prod ∧
      (0 < M * (bs.map (Block.weight T)).prod ↔ 0 < M ∧ ∀ b ∈ bs, b.r < b.q) := by
  rcases hm.eq_or_lt with he | hp
  · simp [← he]
  · obtain ⟨hn,hiff⟩ := family_sign (h hp.ne')
    rw [mul_pos_iff_of_pos_left hp]
    exact ⟨mul_nonneg hp.le hn, hiff.trans (and_iff_right hp).symm⟩

#print axioms Study003.Link.Block.eval
#print axioms Study003.Link.family_eval
#print axioms Study003.Link.family_sign
#print axioms Study003.Link.signed_family
#print axioms Study003.Link.factor_sign
#print axioms Study003.Link.Row.eval
#print axioms Study003.Link.Row.weight_pos
#print axioms Study003.Link.Row.reverse

end
end Study003.Link
