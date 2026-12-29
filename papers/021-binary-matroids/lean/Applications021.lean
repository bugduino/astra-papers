import Guard021
import Params021
import Rectangle021
import Binary021
import Groups021
import Sparse021
import Engine021

/-!
Binary applications of the masked rank obstruction.

The explicit table is independent of the sparse test used to prove the
lower bound. It contains every basis as a row and every nonzero binary
vector as a column. All factorization statements allow real coefficients.
-/

namespace Applications021
noncomputable section
open Finset StrictRank Binary021 Groups021
open scoped Classical

variable {E B X Y J : Type} [Fintype E] [Fintype B]

/-- Ordinary nonnegative factorization, with one term per element of J. -/
def Nonnegative (A : X → Y → ℝ) (J : Type) [Fintype J] : Prop :=
  ∃ (a : J → X → ℝ) (b : J → Y → ℝ),
    (∀ j x, 0 ≤ a j x) ∧ (∀ j y, 0 ≤ b j y) ∧
    ∀ x y, A x y = ∑ j, a j x * b j y

/-- Strict rank as in Hrubeš, with every factor entry positive. -/
def Positive (A : X → Y → ℝ) (J : Type) [Fintype J] : Prop :=
  ∃ (a : J → X → ℝ) (b : J → Y → ℝ),
    (∀ j x, 0 < a j x) ∧ (∀ j y, 0 < b j y) ∧
    ∀ x y, A x y = ∑ j, a j x * b j y

/-- One positive term in addition to the nonnegative terms indexed by J. -/
def Reserved (A : X → Y → ℝ) (J : Type) [Fintype J] : Prop :=
  ∃ (f : X → ℝ) (g : Y → ℝ) (a : J → X → ℝ) (b : J → Y → ℝ),
    (∀ x, 0 < f x) ∧ (∀ y, 0 < g y) ∧
    (∀ j x, 0 ≤ a j x) ∧ (∀ j y, 0 ≤ b j y) ∧
    ∀ x y, A x y = f x * g y + ∑ j, a j x * b j y

/-- Rows are all bases of the fixed simple ground set. -/
abbrev Bases (E B : Type) [Fintype E] [Fintype B] :=
  {u : Finset (Ground E B) // IsBasis u}

/-- The number of basis vectors outside the hyperplane orthogonal to y. -/
def table (u : Bases E B) (y : Nonzero E B) : ℝ :=
  ((u.val \ orthogonal y).card : ℝ)

theorem table_pos (u : Bases E B) (y : Nonzero E B) : 0 < table u y := by
  obtain ⟨v,hv,hn⟩ := not_subset.mp (show ¬u.val ⊆ orthogonal y from
    fun h => rejects y ⟨u.val, u.property, h⟩)
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨v, mem_sdiff.mpr ⟨hv, hn⟩⟩)

theorem table_eq (u : Bases E B) (y : Nonzero E B) :
    table u y = ∑ v, inc u.val v * (1 - inc (orthogonal y) v) := by
  have h : u.val \ orthogonal y = univ.filter (fun v => v ∈ u.val ∧ v ∉ orthogonal y) := by
    ext; simp
  rw [table, h, ← sum_boole]
  apply sum_congr rfl
  intro v _
  by_cases hu : v ∈ u.val <;> by_cases hy : v ∈ orthogonal y <;>
    simp [inc, hu, hy]

theorem table_upper (E B : Type) [Fintype E] [Fintype B] :
    Nonnegative (table (E := E) (B := B)) (Ground E B) := by
  refine ⟨fun v u => inc u.val v, fun v y => 1 - inc (orthogonal y) v, ?_, ?_, table_eq⟩
  · intro j u
    dsimp only [inc]
    split <;> norm_num
  · intro j y
    dsimp only [inc]
    split <;> norm_num

/-- The sparse construction is used only to select rows of the explicit table. -/
theorem subtable {test : Tests E B} (hs : Sparse test) (x : Good test) (y : Nonzero E B) :
    table ⟨chosen hs x, chosen_basis hs x⟩ y = M test x y :=
  (table_eq _ y).trans (incidence hs x y).symm

theorem affine (i : E × B) :
    ∃ (w : Word E B) (c : Bit), ∀ y, Guard021.twist i y = dotW w y + c := by
  refine ⟨fun e j => if e = i.1 ∧ j = i.2 then 1 else 0, 0, ?_⟩
  intro y
  simp [Guard021.twist, dotW, dotB, ite_and, ite_mul, ← ite_sum_zero]

theorem count_eq (test : Tests E B) (x : Good test) (y : Nonzero E B) :
    violations (chars test Guard021.twist) univ x.val y.val = M test x y := by
  simp only [violations, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, deficit, chars,
    Matrix.of_apply, sum_singleton, mul_sum, M, card_filter, Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  change (2 : ℝ)⁻¹ * (1 - signBit (out test x.val y.val i)) = _
  by_cases h : out test x.val y.val i = 0 <;> norm_num [h, signBit]

section Transfer
variable {test : Tests E B} [Fintype J]

/-- Extend row and column factors by zero off the intended rectangle. -/
theorem lift_reserved (fact : Reserved (M test) J) :
    Protected (violations (chars test Guard021.twist) univ)
      (Guard021.injectives test) (Guard021.nonzero E B) J := by
  obtain ⟨f,g,a,b,hf,hg,ha,hb,h⟩ := fact
  let row (u : Good test → ℝ) (x : Word E B) :=
    if hx : Function.Injective (out test x) then u ⟨x,hx⟩ else 0
  let col (u : Nonzero E B → ℝ) (y : Word E B) :=
    if hy : y ≠ 0 then u ⟨y,hy⟩ else 0
  have inj (x) (hx : x ∈ Guard021.injectives test) :
      Function.Injective (out test x) := (mem_filter.mp hx).2
  have nz (y) (hy : y ∈ Guard021.nonzero E B) : y ≠ 0 := (mem_filter.mp hy).2
  refine ⟨row f, col g, fun j => row (a j), fun j => col (b j), ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simpa only [row, dif_pos (inj x hx)] using hf ⟨x, inj x hx⟩
  · intro y hy
    simpa only [col, dif_pos (nz y hy)] using hg ⟨y, nz y hy⟩
  · intro j x
    dsimp only [row]
    split
    · exact ha _ _
    · exact le_rfl
  · intro j y
    dsimp only [col]
    split
    · exact hb _ _
    · exact le_rfl
  · intro x hx y hy
    let u : Good test := ⟨x, inj x hx⟩
    let v : Nonzero E B := ⟨y, nz y hy⟩
    simpa only [row, col, dif_pos (inj x hx), dif_pos (nz y hy)] using
      (count_eq test u v).trans (h u v)

/-- An everywhere-positive column constant suffices for the LP reduction. -/
theorem of_separator (fact : Strict test J) : Reserved (M test) J := by
  obtain ⟨g,a,b,hg,ha,hb,h⟩ := fact
  exact ⟨fun _ => 1, g, a, b, fun _ => one_pos, hg, ha, hb, by simpa using h⟩

theorem restrict_table (hs : Sparse test) (fact : Reserved (table (E := E) (B := B)) J) :
    Reserved (M test) J := by
  obtain ⟨f,g,a,b,hf,hg,ha,hb,h⟩ := fact
  let r (x : Good test) : Bases E B := ⟨chosen hs x, chosen_basis hs x⟩
  exact ⟨fun x => f (r x), g, fun j x => a j (r x), b, fun x => hf _, hg,
    fun j x => ha j _, hb, fun x y => (subtable hs x y).symm.trans (h (r x) y)⟩

/-- In a positive factorization, designate one term and zero it in the
residual sum. Empty index sets cannot represent a positive entry. -/
theorem of_positive {A : X → Y → ℝ} (p : ∃ x y, 0 < A x y) (fact : Positive A J) :
    Reserved A J := by
  obtain ⟨a,b,ha,hb,h⟩ := fact
  have hn : Nonempty J := by
    by_contra hn
    obtain ⟨x,y,hxy⟩ := p
    have hz : (univ : Finset J) = ∅ := by
      exact eq_empty_iff_forall_not_mem.mpr fun j _ => hn ⟨j⟩
    rw [h, hz, sum_empty] at hxy
    exact (lt_irrefl _) hxy
  obtain ⟨i⟩ := hn
  refine ⟨a i, b i, fun j x => if j = i then 0 else a j x, b, ha i, hb i, ?_,
    fun j y => (hb j y).le, ?_⟩
  · intro j x
    by_cases hj : j = i
    · simp [hj]
    · simpa only [if_neg hj] using (ha j x).le
  · intro x y
    rw [h, ← add_sum_erase _ _ (mem_univ i)]
    congr 1
    rw [← add_sum_erase univ (fun j => (if j = i then 0 else a j x) * b j y) (mem_univ i)]
    simp only [if_true, zero_mul, zero_add]
    apply sum_congr rfl
    intro j hj
    rw [if_neg (mem_erase.mp hj).1]

theorem of_shift {A : X → Y → ℝ} {ε : ℝ} (hε : 0 < ε)
    (fact : Nonnegative (fun x y => A x y - ε) J) : Reserved A J := by
  obtain ⟨a,b,ha,hb,h⟩ := fact
  refine ⟨fun _ => 1, fun _ => ε, a, b, fun _ => one_pos, fun _ => hε, ha, hb, ?_⟩
  intro x y
  rw [one_mul, ← h, add_sub_cancel]

end Transfer

section Main

variable {k q : ℕ}

/-- Under the scale hypotheses, the obstruction rules out all small
factorizations with even one everywhere-positive term on the subtable. -/
theorem reserved_lower (hk : 128 ≤ k) (hq : q = 2 ^ k)
    (hE : Fintype.card E = q ^ 2) (hB : Fintype.card B = 1024 * k * q)
    (test : Tests E B)
    (hT : ∀ T : Finset (E × B), T.card ≤ 2*q → 2*T.card ≤ (edge test T).card)
    [Fintype J] (fact : Reserved (M test) J) :
    2 ^ (k * q ^ 2 / 2) < Fintype.card J := by
  let d := q / 128
  let l := 2 ^ (8 * k * q)
  have ht : 2*d ≤ q := by unfold d; omega
  have he : Expansion (edge test) q d (128*d) := by
    rw [show 128*d = q from Params021.quota hk hq]
    exact expansion_twice ht (fun T _ hs => hT T hs)
  have hs : Scales021.Size (Fintype.card E) (Fintype.card B) (Fintype.card (E × B))
      (ball (E × B) q).card d l :=
    Params021.size hk hq hE hB (Fintype.card_prod _ _) rfl rfl (ball_card _ _)
  rw [← Params021.threshold (d := d) (l := l) hk hq rfl rfl]
  exact StrictRank.obstruction (J := J) test Guard021.twist affine he ht hs
    (Guard021.injectives test) (Guard021.nonzero E B)
    (Guard021.injectives_card test) (Guard021.matroid_score test q) (lift_reserved fact)

def threshold (k q : ℕ) := 2 ^ (k * q ^ 2 / 2)

/-- A single package of statements about the specified explicit family. -/
structure Results (E B : Type) [Fintype E] [Fintype B] (k q : ℕ) : Prop where
  sparse : ∃ test : Tests E B, Sparse test ∧
    (∀ T : Finset (E × B), T.card ≤ 2*q → 2*T.card ≤ (edge test T).card) ∧
    ∀ (J : Type) [Fintype J], Reserved (M test) J → threshold k q < Fintype.card J
  pos : ∀ (x : Bases E B) (y : Nonzero E B), 0 < table x y
  ordinary : Nonnegative (table (E := E) (B := B)) (Ground E B)
  reserved : ∀ (J : Type) [Fintype J],
    Reserved (table (E := E) (B := B)) J → threshold k q < Fintype.card J
  strict : ∀ (J : Type) [Fintype J],
    Positive (table (E := E) (B := B)) J → threshold k q < Fintype.card J
  shifted : ∀ (ε : ℝ), 0 < ε → ∀ (J : Type) [Fintype J],
    Nonnegative (fun (x : Bases E B) (y : Nonzero E B) => table x y - ε) J →
      threshold k q < Fintype.card J
  separation : ∀ {J K Z : Type} [Fintype J] [Fintype K] [Fintype Z]
    (lp : LP (Ground E B) J K Z), separates lp →
    threshold k q < Fintype.card J + 3 * Fintype.card (Ground E B)
  base : ∀ {J K Z : Type} [Fintype J] [Fintype K] [Fintype Z]
    (lp : LP (Ground E B) J K Z), projection lp = basePoly E B →
    threshold k q < Fintype.card J + 3 * Fintype.card (Ground E B)
  ground : 2 ^ (k * q) ≤ Fintype.card (Ground E B) ∧
    Fintype.card (Ground E B) ≤ 2 ^ (20000 * k * q)
  growth : ∀ a : ℕ, 40004 * (a + 1) ≤ k →
    Fintype.card (Ground E B) ^ a + 3 * Fintype.card (Ground E B) ≤ threshold k q

/-- Combine the binary guard, sparse expansion, row restriction and LP
transfer. The sparse test occurs only in the proof. -/
theorem applications (hk : 128 ≤ k) (hq : q = 2 ^ k)
    (hE : Fintype.card E = q ^ 2) (hB : Fintype.card B = 1024 * k * q) :
    Results E B k q := by
  obtain ⟨test, hs, hT⟩ := Sparse021.exists_sparse_double (by omega) hq hE hB
  have hard (J : Type) [Fintype J] (f : Reserved (M test) J) :
      threshold k q < Fintype.card J :=
    reserved_lower hk hq hE hB test hT f
  have reserve (J : Type) [Fintype J]
      (f : Reserved (table (E := E) (B := B)) J) :
      threshold k q < Fintype.card J :=
    hard J (restrict_table hs f)
  have sep {J K Z : Type} [Fintype J] [Fintype K] [Fintype Z]
      (lp : LP (Ground E B) J K Z) (hlp : separates lp) :
      threshold k q < Fintype.card J + 3 * Fintype.card (Ground E B) := by
    rw [← factor_count]
    exact hard _ (of_separator (separator_factor hs lp hlp))
  refine ⟨⟨test, hs, hT, hard⟩, table_pos, table_upper E B, reserve, ?_, ?_,
    sep, fun lp hp => sep lp (poly_separates lp hp), Params021.ground_bounds hk hq hE hB, ?_⟩
  · intro J _ fact
    have hp : ∃ (x : Bases E B) (y : Nonzero E B), 0 < table x y := by
      obtain ⟨s,hs'⟩ := basis_exists (E := E) (B := B)
      have hq' : 0 < q := by rw [hq]; positivity
      obtain ⟨e⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card E by rw [hE]; positivity)
      obtain ⟨j⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card B by rw [hB]; positivity)
      let y : Bits E B := fun _ _ => 1
      have hy : y ≠ 0 := fun h => one_ne_zero (congrFun (congrFun h e) j)
      exact ⟨⟨s,hs'⟩, ⟨y,hy⟩, table_pos _ _⟩
    exact reserve _ (of_positive hp fact)
  · intro ε hε J _ fact
    exact reserve _ (of_shift hε fact)
  · intro a ha
    unfold threshold
    rw [← Params021.threshold hk hq rfl rfl]
    exact Params021.ground_superpoly ha hq hE hB rfl rfl

/-- Fixed public dimensions for every k ≥ 128. -/
theorem family (k : ℕ) (hk : 128 ≤ k) :
    Results (Fin ((2 ^ k) ^ 2)) (Fin (1024 * k * 2 ^ k)) k (2 ^ k) :=
  applications hk rfl (Fintype.card_fin _) (Fintype.card_fin _)

end Main

section Consequences
variable {k q a : ℕ} {K Z : Type} [Fintype J] [Fintype K] [Fintype Z]

/-- Every strict factorization eventually uses more than any fixed power
of the number of terms in the displayed ordinary factorization. -/
theorem Results.strict_superpoly (r : Results E B k q) (hk : 40004 * (a + 1) ≤ k)
    (fact : Positive (table (E := E) (B := B)) J) :
    Fintype.card (Ground E B) ^ a < Fintype.card J :=
  lt_of_le_of_lt ((Nat.le_add_right _ _).trans (r.growth a hk)) (r.strict _ fact)

/-- The same threshold works simultaneously for every positive shift. -/
theorem Results.shift_superpoly (r : Results E B k q) (hk : 40004 * (a + 1) ≤ k)
    {ε : ℝ} (hε : 0 < ε)
    (fact : Nonnegative (fun (x : Bases E B) (y : Nonzero E B) => table x y - ε) J) :
    Fintype.card (Ground E B) ^ a < Fintype.card J :=
  lt_of_le_of_lt ((Nat.le_add_right _ _).trans (r.growth a hk)) (r.shifted ε hε _ fact)

theorem Results.separation_superpoly (r : Results E B k q) (hk : 40004 * (a + 1) ≤ k)
    (lp : LP (Ground E B) J K Z) (hp : separates lp) :
    Fintype.card (Ground E B) ^ a < Fintype.card J :=
  Nat.lt_of_add_lt_add_right (lt_of_le_of_lt (r.growth a hk) (r.separation lp hp))

theorem Results.base_superpoly (r : Results E B k q) (hk : 40004 * (a + 1) ≤ k)
    (lp : LP (Ground E B) J K Z) (hp : projection lp = basePoly E B) :
    Fintype.card (Ground E B) ^ a < Fintype.card J :=
  r.separation_superpoly hk lp (poly_separates lp hp)

end Consequences
end
end Applications021
