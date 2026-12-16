import Levels

/-!
The two grid sums for the endpoints of the reduction.
All coordinates are zero-based. The leaf has exactly y(p) choices,
and p precedes q precisely on the assignments with y(p) < y(q).
-/
namespace Study003.Orders
noncomputable section
open Classical Finset

variable {L U : Type} [Fintype L] [Fintype U] {m : ℕ}

def augmented (E : L → U → Prop) (p : U) : Option L → U → Prop
  | none, b => p = b
  | some a, b => E a b

omit [Fintype L] in
theorem leaf_cutoff (E : L → U → Prop) (p : U) (y : U → Fin m) :
    cutoff (augmented E p) y none = (y p).val := by
  apply le_antisymm
  · by_contra! h
    exact (lt_irrefl _) (((below_cutoff _ _ _ _).mp h).2 p rfl)
  · by_contra! h
    apply lt_irrefl (cutoff (augmented E p) y none)
    apply (below_cutoff _ _ _ _).mpr
    refine ⟨h.trans (y p).isLt, ?_⟩
    rintro b (e : p = b)
    exact e ▸ h

def leafWeight (E : L → U → Prop) (m : ℕ) (p : U) :=
  ∑ y : {f : U → Fin m // Function.Injective f}, (y.val p).val * ∏ a : L, cutoff E y.val a

theorem leaf_product (E : L → U → Prop) (m : ℕ) (p : U) :
    (upperGrid (augmented E p) m).card = leafWeight E m p := by
  rw [product_of_minima]
  unfold leafWeight
  apply sum_congr rfl
  intro y _
  rw [Fintype.prod_option, leaf_cutoff]
  rfl

/-- Moving the new element into the lower level preserves its sole edge. -/
def moveLeaf : Option L ⊕ U ≃ Option (L ⊕ U) where
  toFun
    | .inl none => none
    | .inl (some a) => some (.inl a)
    | .inr b => some (.inr b)
  invFun
    | none => .inl none
    | some (.inl a) => .inl (some a)
    | some (.inr b) => .inr b
  left_inv := by rintro ((_ | _) | _) <;> rfl
  right_inv := by rintro (_ | (_ | _)) <;> rfl

omit [Fintype L] [Fintype U] in
theorem move_preserves (E : L → U → Prop) (p : U) (x z : Option L ⊕ U) :
    twoLevels (augmented E p) x z ↔
      leaf (twoLevels E) (.inr p) (moveLeaf x) (moveLeaf z) := by
  rcases x with ((_ | _) | _) <;> rcases z with ((_ | _) | _) <;>
    simp [moveLeaf,leaf,twoLevels,augmented]

theorem leaf_ext_card (E : L → U → Prop) (p : U) (n : ℕ) :
    Fintype.card (Ext (twoLevels (augmented E p)) n) =
    Fintype.card (Ext (leaf (twoLevels E) (.inr p)) n) := by
  symm
  let f : Ext (leaf (twoLevels E) (.inr p)) n → Ext (twoLevels (augmented E p)) n :=
    fun e => ⟨moveLeaf.trans e.val, fun x z h => e.2 _ _ ((move_preserves E p x z).mp h)⟩
  apply Fintype.card_congr
  apply Equiv.ofBijective f
  constructor
  · intro s t h
    apply Subtype.ext
    apply Equiv.ext
    intro x
    obtain ⟨z,rfl⟩ := moveLeaf.surjective x
    exact DFunLike.congr_fun (congrArg Subtype.val h) z
  · intro e
    have pr : ∀ i j, leaf (twoLevels E) (.inr p) i j →
        e.val (moveLeaf.symm i) < e.val (moveLeaf.symm j) := by
      intro i j h
      apply e.2
      rw [move_preserves]
      simpa using h
    refine ⟨⟨moveLeaf.symm.trans e.val,pr⟩,Subtype.ext ?_⟩
    ext x
    simp [f]

theorem leaf_bounds (E : L → U → Prop) (m : ℕ) (p : U) :
    let n := Fintype.card (L ⊕ U) + 1
    let T := m.choose n * Fintype.card (Ext (leaf (twoLevels E) (.inr p)) n)
    T ≤ leafWeight E m p ∧ leafWeight E m p ≤ T + n^2 * m^(n-1) := by
  dsimp only
  rw [← leaf_product]
  have h := two_level_bounds (augmented E p) m
  have hn : Fintype.card (Option L ⊕ U) = Fintype.card (L ⊕ U) + 1 := by
    rw [Fintype.card_congr moveLeaf, Fintype.card_option]
  dsimp only at h
  rw [← product_of_minima, hn, leaf_ext_card] at h
  exact h

variable {A : Type} [Fintype A]

def requireBefore (R : A → A → Prop) (p q : A) (i j : A) : Prop :=
  R i j ∨ (i = p ∧ j = q)

theorem required_count (R : A → A → Prop) (p q : A) :
    Fintype.card (Ext (requireBefore R p q) (Fintype.card A)) = beforeCount R p q := by
  let n := Fintype.card A
  let f : Ext (requireBefore R p q) n → {e : Ext R n // e.val p < e.val q} :=
    fun e => ⟨⟨e.val,fun i j h => e.2 i j (Or.inl h)⟩,e.2 p q (Or.inr ⟨rfl,rfl⟩)⟩
  have bi : Function.Bijective f := by
    constructor
    · intro a b h
      exact Subtype.ext (congrArg (fun e => e.val.val) h)
    · intro e
      refine ⟨⟨e.val.val,?_⟩,rfl⟩
      rintro i j (h|⟨rfl,rfl⟩)
      · exact e.val.2 _ _ h
      · exact e.2
  rw [Fintype.card_congr (Equiv.ofBijective f bi), Fintype.card_subtype]
  rfl

def beforeGrid (E : L → U → Prop) (m : ℕ) (p q : U) :=
  (upperGrid E m).filter fun z => z (.inr p) < z (.inr q)

def beforeWeight (E : L → U → Prop) (m : ℕ) (p q : U) :=
  ∑ y : {f : U → Fin m // Function.Injective f},
    if y.val p < y.val q then ∏ a : L, cutoff E y.val a else 0

theorem before_product (E : L → U → Prop) (m : ℕ) (p q : U) :
    (beforeGrid E m p q).card = beforeWeight E m p q := by
  let f (z : L ⊕ U → Fin m) : ℕ := if z (.inr p) < z (.inr q) then 1 else 0
  let g (t : Choices E m) : ℕ := if t.1.val p < t.1.val q then 1 else 0
  calc
    _ = ∑ z ∈ upperGrid E m, f z := by rw [beforeGrid,card_filter]
    _ = ∑ z : ↥(upperGrid E m), f z.val := (sum_attach _ f).symm
    _ = ∑ t : Choices E m, g t := by
      symm
      exact Fintype.sum_equiv (Equiv.ofBijective _ (combine_bijective E m))
        g (fun z => f z.val) (by rintro ⟨y,x⟩; rfl)
    _ = _ := by
      rw [Fintype.sum_sigma,beforeWeight]
      apply sum_congr rfl
      intro y _
      by_cases h : y.val p < y.val q <;> simp [g,h,Fintype.card_pi]

theorem grid_member (R : A → A → Prop) (z : A → Fin m) :
    z ∈ grid R m ↔ ∀ i j, R i j → z i < z j := by
  simp [grid]

theorem before_bounds (E : L → U → Prop) (m : ℕ) (p q : U) :
    let n := Fintype.card (L ⊕ U)
    let T := m.choose n * beforeCount (twoLevels E) (.inr p) (.inr q)
    T ≤ beforeWeight E m p q ∧ beforeWeight E m p q ≤ T + n^2 * m^(n-1) := by
  dsimp only
  rw [← before_product, ← required_count]
  apply grid_bounds
  · intro z hz
    obtain ⟨h,inj⟩ := mem_filter.mp hz
    have e := (mem_filter.mp h).2
    exact mem_filter.mpr ⟨mem_filter.mpr
      ⟨(grid_member _ _).mpr (fun i j h' => e i j (Or.inl h')),
        fun _ _ he => Sum.inr.inj (inj he)⟩,e _ _ (Or.inr ⟨rfl,rfl⟩)⟩
  · intro z hz
    obtain ⟨h,lt⟩ := mem_filter.mp hz
    apply (grid_member _ _).mpr
    rintro i j (h'|⟨rfl,rfl⟩)
    · exact (mem_filter.mp (mem_filter.mp h).1).2 i j h'
    · exact lt

/-- A tie is exact, or the observed margin must exceed the entire error
on one side. This hypothesis is about grid sums, not extension counts. -/
def resolves (err X Y : ℕ) : Prop :=
  X = Y ∨ Y + err < X ∨ X + err < Y

theorem transfer {c err X Y x y : ℕ} (big : err < c)
    (left : c*x ≤ X ∧ X ≤ c*x + err) (right : c*y ≤ Y ∧ Y ≤ c*y + err)
    (gap : resolves err X Y) : (x = y ↔ X = Y) ∧ (x > y ↔ X > Y) := by
  have separate (u v : ℕ) (h : u < v) : c*u + err < c*v := by
    have le := Nat.mul_le_mul_left c (show u+1 ≤ v from h)
    rw [Nat.mul_succ] at le
    omega
  have sx : x < y → X < Y := fun h =>
    lt_of_le_of_lt left.2 (lt_of_lt_of_le (separate x y h) right.1)
  have sy : y < x → Y < X := fun h =>
    lt_of_le_of_lt right.2 (lt_of_lt_of_le (separate y x h) left.1)
  have same : x = y → X = Y := by
    rintro rfl
    unfold resolves at gap
    omega
  rcases lt_trichotomy x y with h|h|h
  · have := sx h
    omega
  · have := same h
    omega
  · have := sy h
    omega

/-- The order of the endpoints is important. For the leaf difference it
is Q₁ against Q₀. For the probability it is p₀ before p₁ against p₁ before p₀. -/
theorem leaf_tests (E : L → U → Prop) (m : ℕ) (p₀ p₁ : U)
    (large : let n := Fintype.card (L ⊕ U) + 1
             n^2 * m^(n-1) < m.choose n)
    (gap : let n := Fintype.card (L ⊕ U) + 1
           resolves (n^2 * m^(n-1)) (leafWeight E m p₁) (leafWeight E m p₀)) :
    let n := Fintype.card (L ⊕ U) + 1
    let N (p : U) := Fintype.card (Ext (leaf (twoLevels E) (.inr p)) n)
    (N p₁ = N p₀ ↔ leafWeight E m p₁ = leafWeight E m p₀) ∧
    (N p₁ > N p₀ ↔ leafWeight E m p₁ > leafWeight E m p₀) :=
  transfer large (leaf_bounds E m p₁) (leaf_bounds E m p₀) gap

theorem two_level_ext (E : L → U → Prop) :
    Nonempty (Ext (twoLevels E) (Fintype.card (L ⊕ U))) := by
  rw [Fintype.card_sum]
  let e := (Equiv.sumCongr (Fintype.equivFin L) (Fintype.equivFin U)).trans finSumFinEquiv
  refine ⟨e,?_⟩
  rintro (a|a) (b|b) h
  · exact False.elim h
  · change Fin.castAdd (Fintype.card U) (Fintype.equivFin L a) <
      Fin.natAdd (Fintype.card L) (Fintype.equivFin U b)
    exact Nat.lt_of_lt_of_le (Fintype.equivFin L a).isLt (Nat.le_add_right _ _)
  · exact False.elim h
  · exact False.elim h

theorem before_tests (E : L → U → Prop) (m : ℕ) {p₀ p₁ : U}
    (different : p₀ ≠ p₁)
    (large : let n := Fintype.card (L ⊕ U)
             n^2 * m^(n-1) < m.choose n)
    (gap : let n := Fintype.card (L ⊕ U)
           resolves (n^2 * m^(n-1)) (beforeWeight E m p₀ p₁) (beforeWeight E m p₁ p₀)) :
    let P := prob (twoLevels E) (.inr p₀) (.inr p₁)
    (P = 1/2 ↔ beforeWeight E m p₀ p₁ = beforeWeight E m p₁ p₀) ∧
    (P > 1/2 ↔ beforeWeight E m p₀ p₁ > beforeWeight E m p₁ p₀) := by
  have pp := probability_tests (twoLevels E)
    (show Sum.inr p₀ ≠ Sum.inr p₁ from fun h => different (Sum.inr.inj h)) (two_level_ext E)
  have tt := transfer large (before_bounds E m p₀ p₁) (before_bounds E m p₁ p₀) gap
  exact ⟨pp.1.trans tt.1, pp.2.trans tt.2⟩

#print axioms leaf_tests
#print axioms before_tests

/-- For D vertices use m = 8 D s grid labels. An actual margin of s^D
will then suffice. This does not assume any lower bound on the margin. -/
theorem grid_scale (D s : ℕ) (d : 0 < D) (hs : D^2 * (8*D)^(D-1) < s) :
    let m := 8 * D * s
    D^2 * m^(D-1) < s^D ∧ s^D ≤ m.choose D := by
  dsimp only
  have pos : 0 < s := lt_of_le_of_lt (Nat.zero_le _) hs
  constructor
  · rw [mul_pow,← mul_assoc]
    have h := Nat.mul_lt_mul_of_pos_right hs (Nat.pow_pos (n := D-1) pos)
    rw [← pow_succ',Nat.sub_add_cancel d] at h
    exact h
  · apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos D)
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    have ds : D ≤ D*s := Nat.le_mul_of_pos_right _ pos
    calc
      _ ≤ D^D * s^D := Nat.mul_le_mul_right _ (Nat.factorial_le_pow D)
      _ = (D*s)^D := (mul_pow _ _ _).symm
      _ ≤ (8*D*s + 1 - D)^D := Nat.pow_le_pow_left (by rw [mul_assoc]; omega) D
      _ ≤ _ := Nat.pow_sub_le_descFactorial _ _

#print axioms grid_scale

end
end Study003.Orders
