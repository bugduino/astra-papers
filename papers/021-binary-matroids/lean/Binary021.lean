import Lift021
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace Binary021
noncomputable section
open Finset
open scoped Classical

/-!
## A simple binary matroid

The coordinates of a vector are grouped into blocks indexed by E. B indexes the
bits inside a block. All dot products below are in the two-element field.
-/

abbrev Bits (E B : Type) := E → B → ZMod 2
abbrev Tests (E B : Type) := E × B → E → ZMod 2
variable {E B : Type} [Fintype E] [Fintype B]

def blocks (x : Bits E B) : Finset E := univ.filter (fun e => x e ≠ 0)

/-- One element per nonzero vector supported on at most 17 blocks. -/
abbrev Ground (E B : Type) [Fintype E] [Fintype B] :=
  {v : Bits E B // v ≠ 0 ∧ (blocks v).card ≤ 17}

def dot (u v : Bits E B) : ZMod 2 := ∑ e, ∑ j, u e j * v e j

/-- The basis criterion is invertibility of a square matrix with the
listed rows. This works since the ground set includes all unit vectors. -/
def IsBasis (s : Finset (Ground E B)) : Prop :=
  ∃ w : E × B → Ground E B,
    Function.Bijective (fun y : Bits E B => fun i => dot (w i).val y) ∧ s = univ.image w

def containsBasis (s : Finset (Ground E B)) : Prop :=
  ∃ t, IsBasis t ∧ t ⊆ s

private def unitBit (i : E × B) : Bits E B :=
  fun e j => if e = i.1 then (if j = i.2 then 1 else 0) else 0

private lemma unit_dot (i : E × B) (y : Bits E B) : dot (unitBit i) y = y i.1 i.2 := by
  simp [dot, unitBit, ite_mul]

private def unitGround (i : E × B) : Ground E B := by
  refine ⟨unitBit i, ?_, ?_⟩
  · intro h
    have H := congrFun (congrFun h i.1) i.2
    simp [unitBit] at H
  · have h : blocks (unitBit i) ⊆ {i.1} := by
      intro e he
      simp only [blocks, mem_filter, mem_singleton] at *
      by_contra hn
      exact he.2 (by funext j; simp [unitBit,hn])
    exact (card_le_card h).trans (by simp)

theorem basis_exists : ∃ t : Finset (Ground E B), IsBasis t := by
  refine ⟨univ.image unitGround, unitGround, ⟨?_,?_⟩, rfl⟩
  · intro x y he
    funext e j
    simpa only [unitGround, unit_dot] using congrFun he (e,j)
  · intro y
    refine ⟨fun e j => y (e,j), ?_⟩
    funext i
    exact unit_dot i _

private lemma distinct_rows (w : E × B → Ground E B)
    (hw : Function.Surjective (fun y : Bits E B => fun i => dot (w i).val y)) :
    Function.Injective w := by
  intro i j h
  by_contra hn
  obtain ⟨y,hy⟩ := hw (fun k => if i = k then 1 else 0)
  have hi : dot (w i).val y = 1 := by simpa using congrFun hy i
  have hj : dot (w j).val y = 0 := by simpa [hn] using congrFun hy j
  rw [h,hj] at hi
  exact zero_ne_one hi

theorem basis_card {s : Finset (Ground E B)} (hs : IsBasis s) :
    s.card = Fintype.card E * Fintype.card B := by
  obtain ⟨w,hw,rfl⟩ := hs
  rw [card_image_of_injective _ (distinct_rows w hw.2), card_univ, Fintype.card_prod]

/-!
## Sparse tests and invertible rows
-/

def out (test : Tests E B) (x y : Bits E B) (i : E × B) : ZMod 2 :=
  y i.1 i.2 + ∑ e, test i e * (∑ j, x e j * y e j)

def Sparse (test : Tests E B) : Prop :=
  ∀ i, (univ.filter (fun e => test i e ≠ 0)).card ≤ 16

abbrev Good (test : Tests E B) :=
  {x : Bits E B // Function.Injective (out test x)}
abbrev Nonzero (E B : Type) := {y : Bits E B // y ≠ 0}

theorem out_bijective (test : Tests E B) (x : Good test) :
    Function.Bijective (out test x.val) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨x.property, Fintype.card_congr (Equiv.curry E B (ZMod 2)).symm⟩

private def row (test : Tests E B) (x : Bits E B) (i : E × B) : Bits E B :=
  fun e j => unitBit i e j + test i e * x e j

private lemma row_dot (test : Tests E B) (x y : Bits E B) (i : E × B) :
    dot (row test x i) y = out test x y i := by
  unfold out
  rw [← unit_dot i y]
  simp only [dot, row, add_mul, sum_add_distrib, mul_sum, mul_assoc]

private def rowGround {test : Tests E B} (hs : Sparse test) (x : Good test)
    (i : E × B) : Ground E B := by
  refine ⟨row test x.val i, ?_, ?_⟩
  · intro h
    obtain ⟨y,hy⟩ := (out_bijective test x).2 (fun _ => 1)
    have H := row_dot test x.val y i
    rw [h,hy] at H
    simp [dot] at H
  · have h : blocks (row test x.val i) ⊆ insert i.1 (univ.filter (fun e => test i e ≠ 0)) := by
      intro e he
      by_cases hi : e = i.1
      · exact mem_insert.mpr (.inl hi)
      refine mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_univ _, fun hn => ?_⟩))
      exact (mem_filter.mp he).2 (by funext j; simp [row, unitBit, hi, hn])
    exact (card_le_card h).trans ((card_insert_le _ _).trans (Nat.add_le_add_right (hs i) 1))

def chosen {test : Tests E B} (hs : Sparse test) (x : Good test) : Finset (Ground E B) :=
  univ.image (rowGround hs x)

private lemma row_eq {test : Tests E B} (hs : Sparse test) (x : Good test) :
    (fun y : Bits E B => fun i => dot (rowGround hs x i).val y) = out test x.val := by
  funext y i
  exact row_dot test x.val y i

theorem chosen_basis {test : Tests E B} (hs : Sparse test) (x : Good test) :
    IsBasis (chosen hs x) := by
  refine ⟨rowGround hs x, ?_, rfl⟩
  rw [row_eq]
  exact out_bijective _ _


def orthogonal (y : Nonzero E B) : Finset (Ground E B) :=
  univ.filter (fun v => dot v.val y.val = 0)

theorem rejects (y : Nonzero E B) : ¬containsBasis (orthogonal y) := by
  rintro ⟨_,⟨w, hw, rfl⟩, h⟩
  apply y.property
  apply hw.1
  funext i
  have H := (mem_filter.mp (h (mem_image_of_mem w (mem_univ i)))).2
  change dot (w i).val y.val = dot (w i).val 0
  exact H.trans (by simp [dot])

def inc {G : Type} (s : Finset G) (v : G) : ℝ := if v ∈ s then 1 else 0

private lemma inc_cube {G : Type} (s : Finset G) (v : G) : inc s v ∈ Set.Icc (0:ℝ) 1 := by
  unfold inc
  split <;> simp

/-- Count the nonzero coordinates over the binary field, returning a real number. -/
def M (test : Tests E B) (x : Good test) (y : Nonzero E B) : ℝ :=
  ((univ.filter (fun i => out test x.val y.val i ≠ 0)).card : ℝ)

theorem incidence {test : Tests E B} (hs : Sparse test) (x : Good test) (y : Nonzero E B) :
    M test x y = ∑ v, inc (chosen hs x) v * (1 - inc (orthogonal y) v) := by
  have hsurj : Function.Surjective (fun z : Bits E B => fun i => dot (rowGround hs x i).val z) := by
    rw [row_eq]
    exact (out_bijective _ _).2
  have hd := distinct_rows (rowGround hs x) hsurj
  simp only [inc, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter, chosen]
  rw [sum_image (fun _ _ _ _ h => hd h)]
  unfold M
  rw [← sum_boole]
  apply sum_congr rfl
  intro i _
  simp only [orthogonal, mem_filter, mem_univ, true_and, rowGround, row_dot]
  by_cases hn : out test x.val y.val i = 0 <;> simp [hn]

theorem M_positive {test : Tests E B} (x : Good test) (y : Nonzero E B) :
    0 < M test x y := by
  have h : out test x.val y.val ≠ 0 := by
    intro he
    apply y.property
    apply x.property
    rw [he]
    funext i
    simp [out]
  unfold M
  rw [Nat.cast_pos, card_pos]
  by_contra hn
  apply h
  funext i
  by_contra hi
  exact hn ⟨i,mem_filter.mpr ⟨mem_univ i,hi⟩⟩

/-- An ordinary nonnegative factorization with one term per ground-set element. -/
theorem ordinary {test : Tests E B} (hs : Sparse test) :
    ∃ (a : Ground E B → Good test → ℝ) (b : Ground E B → Nonzero E B → ℝ),
      (∀ j x, 0 ≤ a j x) ∧ (∀ j y, 0 ≤ b j y) ∧
        ∀ x y, M test x y = ∑ j, a j x * b j y := by
  exact ⟨fun v x => inc (chosen hs x) v, fun v y => 1 - inc (orthogonal y) v,
    fun _ _ => (inc_cube _ _).1, fun _ _ => sub_nonneg.mpr (inc_cube _ _).2, incidence hs⟩

/-!
## LPs for the base polytope and for the monotone Boolean function
-/

def basePoly (E B : Type) [Fintype E] [Fintype B] : Set (Ground E B → ℝ) :=
  convexHull ℝ {u | ∃ s : Finset (Ground E B), IsBasis s ∧ u = inc s}

/-- A point of the base polytope lies below a Boolean vector exactly when
that vector contains a basis. For rejection use the inequality that at
least one unit of weight falls outside the set. -/
theorem base_iff (s : Finset (Ground E B)) :
    containsBasis s ↔ ∃ u ∈ basePoly E B, u ≤ inc s := by
  constructor
  · rintro ⟨t, ht, h⟩
    refine ⟨inc t, subset_convexHull ℝ _ ⟨t,ht,rfl⟩, fun v => ?_⟩
    by_cases hv : v ∈ t
    · simp [inc, hv, h hv]
    · simpa [inc, hv] using (inc_cube s v).1
  · rintro ⟨u,hu,hle⟩
    by_contra hn
    let outside := univ \ s
    let score : (Ground E B → ℝ) → ℝ := fun z => ∑ v ∈ outside, z v
    have hc : Convex ℝ {z | 1 ≤ score z} := by
      apply convex_halfSpace_ge
      exact ⟨by intros; simp [score,sum_add_distrib], by intros; simp [score,mul_sum]⟩
    have hvalid : basePoly E B ⊆ {z | 1 ≤ score z} := by
      apply convexHull_min _ hc
      rintro _ ⟨t,ht,rfl⟩
      obtain ⟨v,hv,hnv⟩ := not_subset.mp (show ¬t ⊆ s from fun h => hn ⟨t,ht,h⟩)
      change 1 ≤ ∑ j ∈ outside, inc t j
      have hv' : v ∈ outside := mem_sdiff.mpr ⟨mem_univ _,hnv⟩
      have hh := single_le_sum (f := inc t) (fun j _ => (inc_cube t j).1) hv'
      simpa only [show inc t v = 1 by simp [inc,hv]] using hh
    have hpos : 1 ≤ score u := hvalid hu
    have hzero : score u ≤ 0 := by
      apply sum_nonpos
      intro v hv
      exact (hle v).trans (by simp [inc,(mem_sdiff.mp hv).2])
    exact (one_pos.trans_le (hpos.trans hzero)).false


/-- J indexes inequalities, K indexes free equalities, and Z indexes unrestricted
auxiliary variables. Projection is affine. -/
structure LP (G J K Z : Type) where
  A : J → Z → ℝ
  b : J → ℝ
  B : K → Z → ℝ
  r : K → ℝ
  P : G → Z → ℝ
  c : G → ℝ

variable {J K Z : Type} [Fintype J] [Fintype K] [Fintype Z]

def projection {G : Type} (lp : LP G J K Z) : Set (G → ℝ) :=
  {u | ∃ z : Z → ℝ, (∀ j, ∑ i, lp.A j i * z i ≤ lp.b j) ∧
    (∀ k, ∑ i, lp.B k i * z i = lp.r k) ∧
    ∀ v, lp.c v + ∑ i, lp.P v i * z i = u v}

/-- The coordinatewise upper closure of the projection must accept exactly the
sets containing a basis. There is no charge for the final dominance test. -/
def separates (lp : LP (Ground E B) J K Z) : Prop :=
  ∀ s, containsBasis s ↔ ∃ u ∈ projection lp, u ≤ inc s

omit [Fintype J] [Fintype K] in
theorem poly_separates (lp : LP (Ground E B) J K Z)
    (hp : projection lp = basePoly E B) : separates lp := by
  intro s
  rw [hp]
  exact base_iff s

abbrev Factors (E B J : Type) [Fintype E] [Fintype B] :=
  J ⊕ Ground E B ⊕ Ground E B ⊕ Ground E B

theorem factor_count (E B J : Type) [Fintype E] [Fintype B] [Fintype J] :
    Fintype.card (Factors E B J) = Fintype.card J + 3 * Fintype.card (Ground E B) :=
  Lift021.factor_count

/-- One positive term plus a nonnegative summand for each index of I. -/
def Strict (test : Tests E B) (I : Type) [Fintype I] : Prop :=
  ∃ (ε : Nonzero E B → ℝ) (a : I → Good test → ℝ) (d : I → Nonzero E B → ℝ),
    (∀ y, 0 < ε y) ∧ (∀ j x, 0 ≤ a j x) ∧ (∀ j y, 0 ≤ d j y) ∧
    ∀ x y, M test x y = ε y + ∑ j, a j x * d j y

/-- No lower bound is assumed here. A separator would produce the stated
factorization for the matrix of nonzero output counts. -/
theorem separator_factor {test : Tests E B} (hs : Sparse test)
    (lp : LP (Ground E B) J K Z) (hlp : separates lp) : Strict test (Factors E B J) := by
  let U := fun x => inc (chosen hs x)
  let V := fun y : Nonzero E B => inc (orthogonal y)
  have yes (x : Good test) : ∃ z : Z → ℝ, (∀ j, ∑ i, lp.A j i * z i ≤ lp.b j) ∧
      (∀ k, ∑ i, lp.B k i * z i = lp.r k) ∧
      ∀ v, lp.c v + ∑ i, lp.P v i * z i ≤ U x v := by
    obtain ⟨_, ⟨z,ha,hb,hp⟩,hle⟩ :=
      (hlp (chosen hs x)).mp ⟨_,chosen_basis hs x,Subset.rfl⟩
    exact ⟨z, ha, hb, fun v => (hp v).le.trans (hle v)⟩
  have no (y : Nonzero E B) : ¬ ∃ z : Z → ℝ, (∀ j, ∑ i, lp.A j i * z i ≤ lp.b j) ∧
      (∀ k, ∑ i, lp.B k i * z i = lp.r k) ∧
      ∀ v, lp.c v + ∑ i, lp.P v i * z i ≤ V y v := by
    rintro ⟨z,ha,hb,hp⟩
    exact rejects y ((hlp _).mpr ⟨fun v => lp.c v + ∑ i, lp.P v i * z i,
      ⟨z,ha,hb,fun _ => rfl⟩,hp⟩)
  obtain ⟨ε,a,d,he,ha,hd,H⟩ := Lift021.factor_free lp.A lp.b lp.B lp.r lp.P lp.c U V
    (fun _ _ => inc_cube _ _) (fun _ _ => inc_cube _ _) yes no
  exact ⟨ε,a,d,he,ha,hd,fun x y => (incidence hs x y).trans (H x y)⟩

theorem poly_factor {test : Tests E B} (hs : Sparse test)
    (lp : LP (Ground E B) J K Z) (hp : projection lp = basePoly E B) :
    Strict test (Factors E B J) :=
  separator_factor hs lp (poly_separates lp hp)


/-!
## Size of the explicit ground set
-/

/-- Repeat occupied blocks as necessary to write a list of exactly 17
(block index, block value) pairs. -/
private lemma listing (v : Ground E B) :
    ∃ f : Fin 17 → E, ∀ e, v.val e ≠ 0 → ∃ j, f j = e := by
  let s := blocks v.val
  have hn : Nonempty ↥s := by
    by_contra he
    apply v.property.1
    funext e
    by_contra h
    exact he ⟨⟨e, mem_filter.mpr ⟨mem_univ _, h⟩⟩⟩
  letI := hn
  have hc : Fintype.card ↥s ≤ Fintype.card (Fin 17) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    exact v.property.2
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hc
  refine ⟨fun i => (Function.invFun g i).val, fun e he => ?_⟩
  let k : s := ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  exact ⟨g k, congrArg Subtype.val (Function.leftInverse_invFun g.injective k)⟩

theorem size_upper (E B : Type) [Fintype E] [Fintype B] :
    Fintype.card (Ground E B) ≤ (Fintype.card E * 2 ^ Fintype.card B)^17 := by
  choose f hf using (listing (E := E) (B := B))
  let code := fun v : Ground E B => fun i => (f v i, v.val (f v i))
  have read (u v : Ground E B) (h : code u = code v) (e : E) (he : u.val e ≠ 0) :
      u.val e = v.val e := by
    obtain ⟨i,rfl⟩ := hf u e he
    have hi : f u i = f v i := congrArg Prod.fst (congrFun h i)
    have hv : u.val (f u i) = v.val (f v i) := congrArg Prod.snd (congrFun h i)
    rw [← hi] at hv
    exact hv
  have inj : Function.Injective code := by
    intro u v h
    apply Subtype.ext
    funext e
    by_cases hu : u.val e = 0
    · by_cases hv : v.val e = 0
      · exact hu.trans hv.symm
      · exact (read v u h.symm e hv).symm
    · exact read u v h e hu
  have h := Fintype.card_le_of_injective code inj
  simpa only [Fintype.card_pi_const, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, ZMod.card] using h

/-- All nonzero vectors on any chosen 17 blocks are present. -/
theorem size_lower (E B : Type) [Fintype E] [Fintype B] (h : 17 ≤ Fintype.card E) :
    2 ^ (17 * Fintype.card B) - 1 ≤ Fintype.card (Ground E B) := by
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 17) ≤ Fintype.card E by simpa using h)
  let embed : Nonzero (Fin 17) B → Ground E B := fun v =>
    ⟨Function.extend g v.val 0, by
      intro hz
      apply v.property
      funext i
      exact (g.injective.extend_apply v.val 0 i).symm.trans (congrFun hz (g i)), by
      have sub : blocks (Function.extend g v.val 0) ⊆ univ.image g := by
        intro e he
        by_contra hn
        have hne : ¬∃ i, g i = e := by simpa using hn
        exact (mem_filter.mp he).2 (Function.extend_apply' (f := g) v.val (0 : Bits E B) e hne)
      exact (card_le_card sub).trans (card_image_le.trans (by simp))⟩
  have inj : Function.Injective embed := by
    intro u v huv
    apply Subtype.ext
    funext i
    exact (g.injective.extend_apply u.val 0 i).symm.trans
      ((congrFun (congrArg Subtype.val huv) (g i)).trans (g.injective.extend_apply v.val 0 i))
  have hi := Fintype.card_le_of_injective embed inj
  have card : Fintype.card (Nonzero (Fin 17) B) = 2 ^ (17 * Fintype.card B) - 1 := by
    unfold Nonzero Bits
    rw [Fintype.card_subtype, filter_ne', card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_pi_const, Fintype.card_fun, ZMod.card, Nat.mul_comm 17, pow_mul]
  rwa [card] at hi

end
end Binary021
