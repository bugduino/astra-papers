import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Lagrange

/-!
# Polynomial recoloring in Study 002, Section 6

Each slot supplies a univariate polynomial and a desired color. The
marked slot must be separated from each unmarked slot at a witness
parameter. The other slots request their old colors at a common parameter.
The slot indices need not represent distinct positions.

The main theorem assumes a family of maps covering all prescriptions on
at most 2b field elements and an injective system of polynomial names.
It verifies the recoloring step, including existence of separating
witnesses and interpolation. It does not construct the small covering
family or prove the communication, circuit size or time estimates.
-/

namespace Hazard.Recolor
noncomputable section
open Classical Finset Polynomial

inductive Color where
  | A | B | U
  deriving DecidableEq

variable {K I J : Type} [Field K] [Fintype K]

omit [Fintype K] in
/-- At the old parameter the unmarked slots still use the old map. -/
theorem different_demands (p : I → K[X]) (want : I → Color) (m : I)
    (old : K → Color) (t₀ : K) (w : I → K)
    (keep : ∀ i, i ≠ m → want i = old ((p i).eval t₀))
    (witness : ∀ i, i ≠ m → (p i).eval (w i) ≠ (p m).eval (w i)) :
    ∀ i j, want i ≠ want j → p i ≠ p j := by
  intro i j h e
  have ne : i ≠ j := fun r => h (congrArg want r)
  by_cases a : i = m
  · subst i
    exact witness j (Ne.symm ne) (congrArg (eval (w j)) e.symm)
  by_cases b : j = m
  · subst j
    exact witness i ne (congrArg (eval (w i)) e)
  exact h (by rw [keep i a, keep j b, e])

def bad {C : Type} [DecidableEq C] (p : I → K[X]) (want : I → C) (s : Finset I) : Finset K :=
  univ.filter fun t => ∃ i ∈ s, ∃ j ∈ s,
    want i ≠ want j ∧ (p i).eval t = (p j).eval t

/-- Count each unordered pair at most once, even when some slots coincide. -/
theorem bad_card {C : Type} [DecidableEq C] (p : I → K[X]) (want : I → C) (s : Finset I) (d : ℕ)
    (deg : ∀ i, (p i).natDegree ≤ d)
    (sep : ∀ i j, want i ≠ want j → p i ≠ p j) :
    (bad p want s).card ≤ s.card.choose 2 * d := by
  have root (i j : I) (t : K) (ne : want i ≠ want j)
      (e : (p i).eval t = (p j).eval t) : t ∈ (p i - p j).roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots (sub_ne_zero.mpr (sep i j ne)), IsRoot.def,
      eval_sub, sub_eq_zero]
    exact e
  induction s using Finset.induction_on with
  | empty => simp [bad]
  | @insert i s hi ih =>
    let R := fun j => (p i - p j).roots.toFinset
    have hc : (s.biUnion R).card ≤ s.card * d :=
      card_biUnion_le_card_mul _ _ _ (fun j _ =>
        (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
          ((natDegree_sub_le _ _).trans (max_le (deg i) (deg j)))))
    have sub : bad p want (insert i s) ⊆ s.biUnion R ∪ bad p want s := by
      intro t ht
      obtain ⟨_, a, ha, b, hb, ne, e⟩ := mem_filter.mp ht
      rcases mem_insert.mp ha with rfl | ha₁ <;> rcases mem_insert.mp hb with rfl | hb₁
      · exact (ne rfl).elim
      · exact mem_union_left _ (mem_biUnion.mpr ⟨b,hb₁,root _ _ _ ne e⟩)
      · exact mem_union_left _ (mem_biUnion.mpr ⟨a,ha₁,root _ _ _ ne.symm e.symm⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,a,ha₁,b,hb₁,ne,e⟩)
    rw [card_insert_of_not_mem hi, Nat.choose_succ_succ' _ 1, Nat.choose_one_right, add_mul]
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add hc ih))

omit [Field K] in
/-- The field size in the paper leaves room for at least one good parameter. -/
theorem room (b : ℕ) (large : 16*b^5 < Fintype.card K) :
    (2*b).choose 2 * (2*b^3) < Fintype.card K := by
  apply lt_of_le_of_lt _ large
  have h : (2*b).choose 2 ≤ 2*b^2 := by
    rw [Nat.choose_two_right]
    have := Nat.mul_le_mul_left (2*b) (Nat.sub_le (2*b) 1)
    rw [show 2*b*(2*b) = 2*b^2*2 by ring] at this
    omega
  calc
    _ ≤ 2*b^2 * (2*b^3) := Nat.mul_le_mul_right _ h
    _ = 4*b^5 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

/-- A fixed public ordering specifies which suitable item is first. -/
def First {T : Type} [Fintype T] (order : T ≃ Fin (Fintype.card T))
    (ok : T → Prop) (x : T) : Prop :=
  ok x ∧ ∀ y, ok y → order x ≤ order y

theorem First.unique {T : Type} [Fintype T] {order : T ≃ Fin (Fintype.card T)}
    {ok : T → Prop} {x y : T} (hx : First order ok x) (hy : First order ok y) : x = y :=
  order.injective (le_antisymm (hx.2 y hy.1) (hy.2 x hx.1))

private theorem first_exists {T : Type} [Fintype T] (order : T ≃ Fin (Fintype.card T))
    (ok : T → Prop) (h : ∃ x, ok x) : ∃ x, First order ok x := by
  let s := univ.filter ok
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy,le⟩ := exists_min_image s order ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  exact ⟨y,(mem_filter.mp hy).2,fun z hz => le z (mem_filter.mpr ⟨mem_univ _,hz⟩)⟩

/-- A family can realize every prescription on at most 2b distinct values. -/
def Covers (b : ℕ) (maps : J → K → Color) : Prop :=
  ∀ s : Finset K, s.card ≤ 2*b → ∀ paint : K → Color,
    ∃ j, ∀ z ∈ s, maps j z = paint z

omit [Field K] [Fintype K] in
theorem all_maps_cover (b : ℕ) : Covers b (fun f : K → Color => f) :=
  fun _ _ paint => ⟨paint,fun _ _ => rfl⟩

def Good (p : I → K[X]) (want : I → Color) (t : K) : Prop :=
  ∀ i j, (p i).eval t = (p j).eval t → want i = want j

variable [Fintype I] [Fintype J]

omit [Field K] [Fintype K] [Fintype J] in
theorem compatible {b : ℕ} (maps : J → K → Color) (cover : Covers b maps)
    (n : Fintype.card I ≤ 2*b) (v : I → K) (want : I → Color)
    (h : ∀ i j, v i = v j → want i = want j) :
    ∃ j, ∀ i, maps j (v i) = want i := by
  let paint : K → Color := fun z =>
    if r : ∃ i, v i = z then want r.choose else Color.U
  have hn : (univ.image v).card ≤ 2*b := card_image_le.trans (by simpa using n)
  obtain ⟨j,hj⟩ := cover _ hn paint
  refine ⟨j, fun i => ?_⟩
  have e : ∃ k, v k = v i := ⟨i,rfl⟩
  rw [hj (v i) (mem_image_of_mem v (mem_univ _))]
  exact (dif_pos e).trans (h _ _ e.choose_spec)

/-- The collision bound and the first compatible parameter and map.
No distinctness is needed between two slots requesting the same color. -/
theorem first_good {b : ℕ} (large : 16*b^5 < Fintype.card K)
    (n : Fintype.card I ≤ 2*b) (p : I → K[X]) (want : I → Color)
    (deg : ∀ i, (p i).natDegree ≤ 2*b^3)
    (sep : ∀ i j, want i ≠ want j → p i ≠ p j)
    (maps : J → K → Color) (cover : Covers b maps)
    (order : K ≃ Fin (Fintype.card K)) (index : J ≃ Fin (Fintype.card J)) :
    (bad p want univ).card ≤ (2*b).choose 2 * (2*b^3) ∧
    (2*b).choose 2 * (2*b^3) < Fintype.card K ∧
    ∃ t j, First order (Good p want) t ∧
      First index (fun a => ∀ i, maps a ((p i).eval t) = want i) j := by
  have hc := bad_card p want univ _ deg sep
  rw [card_univ] at hc
  have bound := hc.trans (Nat.mul_le_mul_right _ (Nat.choose_le_choose 2 n))
  refine ⟨bound,room b large,?_⟩
  have ex : ∃ t, Good p want t := by
    by_contra h
    have sub : univ ⊆ bad p want univ := by
      intro t _
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      by_contra ht
      apply h
      refine ⟨t, fun i j he => ?_⟩
      by_contra he'
      exact ht ⟨i,mem_univ _,j,mem_univ _,he',he⟩
    exact (Nat.not_le.mpr (bound.trans_lt (room b large))) (by simpa using card_le_card sub)
  obtain ⟨t,ht⟩ := first_exists order _ ex
  obtain ⟨j,hj⟩ := first_exists index _ (compatible maps cover n
    (fun i => (p i).eval t) want ht.1)
  exact ⟨t,j,ht,hj⟩

/-- The public tests on the reported polynomials suffice, even for
reports that do not arise from real slots. For fixed public orderings
there is a unique first parameter and first compatible map. -/
theorem from_reports {b : ℕ} (large : 16*b^5 < Fintype.card K)
    (n : Fintype.card I ≤ 2*b) (p : I → K[X]) (want : I → Color)
    (deg : ∀ i, (p i).natDegree ≤ 2*b^3)
    (m : I) (old : K → Color) (t₀ : K) (w : I → K)
    (keep : ∀ i, i ≠ m → want i = old ((p i).eval t₀))
    (witness : ∀ i, i ≠ m → (p i).eval (w i) ≠ (p m).eval (w i))
    (maps : J → K → Color) (cover : Covers b maps)
    (order : K ≃ Fin (Fintype.card K)) (index : J ≃ Fin (Fintype.card J)) :
    (bad p want univ).card ≤ (2*b).choose 2 * (2*b^3) ∧
    (2*b).choose 2 * (2*b^3) < Fintype.card K ∧
    ∃! choice : K × J, First order (Good p want) choice.1 ∧
      First index (fun a => ∀ i, maps a ((p i).eval choice.1) = want i) choice.2 := by
  have sep := different_demands p want m old t₀ w keep witness
  obtain ⟨hc,lt,t,j,ht,hj⟩ := first_good large n p want deg sep maps cover order index
  refine ⟨hc,lt,⟨t,j⟩,⟨ht,hj⟩,?_⟩
  rintro ⟨t',j'⟩ ⟨ht',hj'⟩
  have e : t' = t := ht'.unique ht
  subst t'
  exact Prod.ext rfl (hj'.unique hj)

variable {D P : Type}

/-- A name is a sum of the monomials whose coefficient bit is one.
Each monomial is a list of coordinate indices, allowing repetitions. -/
abbrev Name (D : Type) := Finset (List D)

def atPoint (a : Name D) (z : D → K) : K :=
  ∑ r ∈ a, (r.map z).prod

def along (a : Name D) (curve : D → K[X]) : K[X] :=
  ∑ r ∈ a, (r.map curve).prod

def point (curve : D → K[X]) (t : K) : D → K :=
  fun x => (curve x).eval t

omit [Fintype K] in
theorem along_eval (a : Name D) (curve : D → K[X]) (t : K) :
    (along a curve).eval t = atPoint a (point curve t) := by
  simp only [along, atPoint, eval_finset_sum, eval_list_prod, List.map_map]
  rfl

omit [Fintype K] in
theorem along_degree {b : ℕ} (a : Name D) (curve : D → K[X])
    (size : ∀ r ∈ a, r.length ≤ b^2) (low : ∀ x, (curve x).natDegree ≤ 2*b) :
    (along a curve).natDegree ≤ 2*b^3 := by
  have bound (r : List D) : (r.map curve).prod.natDegree ≤ r.length * (2*b) := by
    induction r with
    | nil => simp
    | cons x r ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons, add_mul, one_mul, add_comm]
      exact natDegree_mul_le.trans (Nat.add_le_add (low x) ih)
  apply natDegree_sum_le_of_forall_le
  intro r hr
  exact (bound r).trans ((Nat.mul_le_mul_right _ (size r hr)).trans (le_of_eq (by ring)))

omit [Fintype K] in
/-- Use one interpolation node per slot. The marked node carries the old
point and the remaining nodes carry separation witnesses. -/
theorem curve_exists {b : ℕ} (n : Fintype.card I ≤ 2*b)
    (nodes : I ↪ K) (z : I → D → K) :
    ∃ curve : D → K[X], (∀ i, point curve (nodes i) = z i) ∧
      ∀ x, (curve x).natDegree ≤ 2*b := by
  have inj : Set.InjOn nodes (↑(univ : Finset I)) := Set.injOn_of_injective nodes.injective
  refine ⟨fun x => Lagrange.interpolate univ nodes (fun i => z i x), ?_, ?_⟩
  · intro i
    funext x
    exact Lagrange.eval_interpolate_at_node (fun j => z j x) inj (mem_univ i)
  · intro x
    apply (natDegree_le_of_degree_le
      (Lagrange.degree_interpolate_le (fun j => z j x) inj)).trans
    rw [card_univ]
    omega

/-- Recolor one marked position in a block. Other slots may repeat the
same position, including repetitions across the two parties. The inputs
are the separating name system and the covering map family of Lemma 4. -/
theorem recolor {b : ℕ} (large : 16*b^5 < Fintype.card K)
    (n : Fintype.card I ≤ 2*b) (name : P → Name D)
    (size : ∀ x, ∀ r ∈ name x, r.length ≤ b^2)
    (distinguish : ∀ x y, x ≠ y → ∃ z : D → K, atPoint (name x) z ≠ atPoint (name y) z)
    (slot : I → P) (m : I) (unique : ∀ i, i ≠ m → slot i ≠ slot m)
    (maps : J → K → Color) (cover : Covers b maps) (old : J) (z₀ : D → K)
    (owner : Color) :
    ∃ (z : D → K) (j : J),
      maps j (atPoint (name (slot m)) z) = owner ∧
      ∀ i, i ≠ m → maps j (atPoint (name (slot i)) z) =
        maps old (atPoint (name (slot i)) z₀) := by
  have room' : Fintype.card I ≤ Fintype.card K := by
    have le : b ≤ b^5 := Nat.le_self_pow (by decide : 5 ≠ 0) b
    omega
  obtain ⟨nodes⟩ := Function.Embedding.nonempty_of_card_le room'
  have witnesses (i : I) : ∃ z : D → K, (i = m → z = z₀) ∧
      (i ≠ m → atPoint (name (slot i)) z ≠ atPoint (name (slot m)) z) := by
    by_cases h : i = m
    · exact ⟨z₀,fun _ => rfl, fun hn => (hn h).elim⟩
    obtain ⟨z,hz⟩ := distinguish _ _ (unique i h)
    exact ⟨z,fun he => (h he).elim,fun _ => hz⟩
  choose z hz hw using witnesses
  obtain ⟨curve,hit,low⟩ := curve_exists n nodes z
  let p := fun i => along (name (slot i)) curve
  let want := fun i => if i = m then owner else maps old (atPoint (name (slot i)) z₀)
  have at_node (i j : I) : (p i).eval (nodes j) = atPoint (name (slot i)) (z j) := by
    unfold p
    rw [along_eval, hit]
  have sep : ∀ i j, want i ≠ want j → p i ≠ p j := by
    apply different_demands p want m (maps old) (nodes m) nodes
    · intro i hi
      rw [at_node, hz m rfl]
      exact if_neg hi
    · intro i hi
      rw [at_node, at_node]
      exact hw i hi
  have deg : ∀ i, (p i).natDegree ≤ 2*b^3 := fun i =>
    along_degree _ _ (size (slot i)) low
  obtain ⟨_,_,t,j,_,hj⟩ := first_good large n p want deg sep maps cover
    (Fintype.equivFin K) (Fintype.equivFin J)
  refine ⟨point curve t,j,?_,?_⟩
  · simpa only [p, along_eval, want, if_true] using hj.1 m
  · intro i hi
    simpa only [p, along_eval, want, if_neg hi] using hj.1 i

/-- Interpret the coefficient-bit representation as a multivariate polynomial. -/
def formalName (K : Type) [Field K] (a : Name D) : MvPolynomial D K :=
  ∑ r ∈ a, (r.map (fun x => (MvPolynomial.X x : MvPolynomial D K))).prod

omit [Fintype K] in
theorem formal_eval (a : Name D) (z : D → K) :
    MvPolynomial.eval z (formalName K a) = atPoint a z := by
  simp [formalName, atPoint, map_list_prod, List.map_map, Function.comp_def]

omit [Fintype K] in
theorem formal_degree {b : ℕ} (a : Name D) (size : ∀ r ∈ a, r.length ≤ b^2) :
    (formalName K a).totalDegree ≤ b^2 := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro r hr
  apply (MvPolynomial.totalDegree_list_prod _).trans
  simpa [List.map_map, Function.comp_def, MvPolynomial.totalDegree_X] using size r hr

/-- Distinct polynomial names give the required witnesses over the finite field. -/
theorem witnesses [Finite D] {b : ℕ} (large : 16*b^5 < Fintype.card K)
    (name : P → Name D) (size : ∀ x, ∀ r ∈ name x, r.length ≤ b^2)
    (distinct : Function.Injective (fun x => formalName K (name x))) :
    ∀ x y, x ≠ y → ∃ z : D → K, atPoint (name x) z ≠ atPoint (name y) z := by
  have small : b^2 ≤ Fintype.card K - 1 := by
    have le : b^2 ≤ b^5 := by
      by_cases h : b = 0
      · simp [h]
      exact Nat.pow_le_pow_right (by omega) (by decide)
    omega
  have low (x : P) : formalName K (name x) ∈
      MvPolynomial.restrictDegree D K (Fintype.card K - 1) := by
    apply MvPolynomial.restrictTotalDegree_le_restrictDegree
    apply (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
    exact (formal_degree _ (size x)).trans small
  intro x y hxy
  by_contra! h
  apply hxy
  apply distinct
  apply sub_eq_zero.mp
  apply MvPolynomial.eq_zero_of_eval_eq_zero D K
  · intro z
    rw [map_sub, formal_eval, formal_eval, h z, sub_self]
  · exact Submodule.sub_mem _ (low x) (low y)

/-- One color change with every other requested color preserved. The
initial names are formally distinct and have bounded monomial length.
The small family of field maps is supplied through its covering property. -/
theorem polynomial_recolor [Finite D] {b : ℕ} (large : 16*b^5 < Fintype.card K)
    (n : Fintype.card I ≤ 2*b) (name : P → Name D)
    (size : ∀ x, ∀ r ∈ name x, r.length ≤ b^2)
    (distinct : Function.Injective (fun x => formalName K (name x)))
    (slot : I → P) (m : I) (unique : ∀ i, i ≠ m → slot i ≠ slot m)
    (maps : J → K → Color) (cover : Covers b maps) (old : J) (z₀ : D → K)
    (owner : Color) :
    ∃ (z : D → K) (j : J),
      maps j (atPoint (name (slot m)) z) = owner ∧
      ∀ i, i ≠ m → maps j (atPoint (name (slot i)) z) =
        maps old (atPoint (name (slot i)) z₀) :=
  recolor large n name size (witnesses large name size distinct) slot m unique
    maps cover old z₀ owner


/-- The exponent vector of a monomial records occurrences of each variable. -/
def exponents : List D → (D →₀ ℕ)
  | [] => 0
  | x :: r => Finsupp.single x 1 + exponents r

omit [Fintype K] in
private theorem term_eq (r : List D) :
    (r.map (fun x => (MvPolynomial.X x : MvPolynomial D K))).prod =
      MvPolynomial.monomial (exponents r) (1 : K) := by
  induction r with
  | nil => rfl
  | cons x r ih =>
    rw [List.map_cons, List.prod_cons, ih, MvPolynomial.X, MvPolynomial.monomial_mul,
      exponents, one_mul]

variable {S : Type}

/-- The set of bit indices whose value is one specifies a polynomial name. -/
def encode (terms : S → List D) (bits : Finset S) : Name D := bits.image terms

omit [Fintype K] in
theorem coefficient_bit (terms : S → List D)
    (diff : Function.Injective (fun i => exponents (terms i)))
    (bits : Finset S) (i : S) :
    MvPolynomial.coeff (exponents (terms i)) (formalName K (encode terms bits)) =
      if i ∈ bits then 1 else 0 := by
  have inj : Function.Injective terms := fun _ _ h => diff (congrArg exponents h)
  have iff (j : S) : exponents (terms j) = exponents (terms i) ↔ j = i := diff.eq_iff
  unfold formalName encode
  rw [sum_image inj.injOn, MvPolynomial.coeff_sum]
  simp only [term_eq, MvPolynomial.coeff_monomial, iff]
  simp

omit [Fintype K] in
theorem distinct_names (terms : S → List D)
    (diff : Function.Injective (fun i => exponents (terms i)))
    (bits : P → Finset S) (inj : Function.Injective bits) :
    Function.Injective (fun x => formalName K (encode terms (bits x))) := by
  intro x y he
  apply inj
  ext i
  have eq := congrArg (MvPolynomial.coeff (exponents (terms i))) he
  change MvPolynomial.coeff _ (formalName K (encode terms (bits x))) =
    MvPolynomial.coeff _ (formalName K (encode terms (bits y))) at eq
  rw [coefficient_bit terms diff, coefficient_bit terms diff] at eq
  by_cases hx : i ∈ bits x <;> by_cases hy : i ∈ bits y <;> simp [hx,hy] at eq ⊢

/-- Lemma 4's color change, starting with distinct bit strings and
distinct monomials of length at most b². -/
theorem bit_recolor [Finite D] {b : ℕ} (large : 16*b^5 < Fintype.card K)
    (n : Fintype.card I ≤ 2*b) (terms : S → List D)
    (size : ∀ i, (terms i).length ≤ b^2)
    (diff : Function.Injective (fun i => exponents (terms i)))
    (bits : P → Finset S) (inj : Function.Injective bits)
    (slot : I → P) (m : I) (unique : ∀ i, i ≠ m → slot i ≠ slot m)
    (maps : J → K → Color) (cover : Covers b maps) (old : J) (z₀ : D → K)
    (owner : Color) :
    ∃ (z : D → K) (j : J),
      maps j (atPoint (encode terms (bits (slot m))) z) = owner ∧
      ∀ i, i ≠ m → maps j (atPoint (encode terms (bits (slot i))) z) =
        maps old (atPoint (encode terms (bits (slot i))) z₀) := by
  apply polynomial_recolor large n (fun x => encode terms (bits x)) _
    (distinct_names terms diff bits inj) slot m unique maps cover old z₀ owner
  intro x r hr
  obtain ⟨i,_,rfl⟩ := mem_image.mp hr
  exact size i

#print axioms different_demands
#print axioms bad_card
#print axioms room
#print axioms compatible
#print axioms first_good
#print axioms from_reports
#print axioms along_eval
#print axioms along_degree
#print axioms curve_exists
#print axioms recolor
#print axioms formal_eval
#print axioms formal_degree
#print axioms witnesses
#print axioms polynomial_recolor
#print axioms coefficient_bit
#print axioms distinct_names
#print axioms bit_recolor

end
end Hazard.Recolor
