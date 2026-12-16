import Transfers
import Link

/-!
The endpoint factor of §3 in the same normalization as the link proof.
If each upper vertex has some lower neighbor, a zero upper coordinate
kills the product. This makes all remaining upper coordinates strictly
between zero and one without changing the sum on a finite grid.
-/
namespace Study003.Orders
noncomputable section
open Classical Finset
open Study003.Link (Test Pair terminal)

variable {L U : Type} [Fintype L] [Fintype U] {m : ℕ}

abbrev Label (U : Type) (m : ℕ) := {y : U → Fin m // Function.Injective y}

def coord (y : Label U m) (p : U) : ℝ := ((y.val p).val : ℝ) / m

def interior (U : Type) [Fintype U] (m : ℕ) : Finset (Label U m) :=
  univ.filter (fun y => ∀ u, 0 < (y.val u).val)

omit [Fintype U] in
theorem coord_lt (y : Label U m) (p q : U) :
    coord y p < coord y q ↔ y.val p < y.val q := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (y.val p).isLt)
  rw [coord,coord,div_lt_div_iff_of_pos_right hm,Nat.cast_lt]
  rfl

theorem coord_range (y : Label U m) (hy : y ∈ interior U m) (p : U) :
    0 < coord y p ∧ coord y p < 1 := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (y.val p).isLt)
  exact ⟨div_pos (Nat.cast_pos.mpr ((mem_filter.mp hy).2 p)) hm,
    (div_lt_one hm).mpr (Nat.cast_lt.mpr (y.val p).isLt)⟩

def scaledProduct (E : L → U → Prop) (y : Label U m) : ℝ :=
  ∏ a : L, (cutoff E y.val a : ℝ) / (m : ℝ)

theorem boundary_zero (E : L → U → Prop) (covered : ∀ b, ∃ a, E a b)
    (y : Label U m) (h : y ∉ interior U m) : scaledProduct E y = 0 := by
  simp only [interior,mem_filter,mem_univ,true_and,not_forall,not_lt] at h
  obtain ⟨b,hb⟩ := h
  obtain ⟨a,ha⟩ := covered b
  have zero : cutoff E y.val a = 0 := by
    by_contra! h'
    have hpos := (below_cutoff E y.val a 0).mp (Nat.pos_of_ne_zero h')
    exact not_lt_of_ge hb (hpos.2 b ha)
  exact prod_eq_zero (mem_univ a) (by simp [zero])

theorem scaled_product (E : L → U → Prop) (y : Label U m) (hm : 0 < m) :
    (m : ℝ)^(Fintype.card L) * scaledProduct E y = ↑(∏ a : L, cutoff E y.val a) := by
  rw [scaledProduct,prod_div_distrib,prod_const,card_univ,Nat.cast_prod]
  exact mul_div_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hm.ne'))

def endpoint (test : Test) (E : L → U → Prop) (y : Label U m) (p₀ p₁ : U) : ℝ :=
  terminal test ⟨coord y p₀,coord y p₁⟩ * scaledProduct E y

def interiorSum (test : Test) (E : L → U → Prop) (m : ℕ) (p₀ p₁ : U) : ℝ :=
  ∑ y ∈ interior U m, endpoint test E y p₀ p₁

theorem interior_sum (test : Test) (E : L → U → Prop) (covered : ∀ b, ∃ a, E a b)
    (m : ℕ) (p₀ p₁ : U) :
    interiorSum test E m p₀ p₁ = ∑ y : Label U m, endpoint test E y p₀ p₁ := by
  apply sum_subset (subset_univ _)
  intro y _ h
  rw [endpoint, boundary_zero E covered y h,mul_zero]

theorem leaf_endpoint (E : L → U → Prop) (covered : ∀ b, ∃ a, E a b)
    (hm : 0 < m) (p₀ p₁ : U) :
    (m : ℝ)^(Fintype.card L + 1) * interiorSum .leaf E m p₀ p₁ =
      (leafWeight E m p₁ : ℝ) - leafWeight E m p₀ := by
  rw [interior_sum _ _ covered, mul_sum, leafWeight,leafWeight,Nat.cast_sum,
    Nat.cast_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro y _
  rw [Nat.cast_mul,Nat.cast_mul,← scaled_product E y hm,pow_succ,endpoint]
  simp only [terminal,coord]
  have z : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [← sub_div, mul_assoc, ← mul_assoc (m : ℝ),mul_div_cancel₀ _ z]
  ring

theorem order_endpoint (E : L → U → Prop) (covered : ∀ b, ∃ a, E a b)
    (hm : 0 < m) (p₀ p₁ : U) :
    (m : ℝ)^(Fintype.card L) * interiorSum .order E m p₀ p₁ =
      (beforeWeight E m p₀ p₁ : ℝ) - beforeWeight E m p₁ p₀ := by
  rw [interior_sum _ _ covered, mul_sum,beforeWeight,beforeWeight,Nat.cast_sum,
    Nat.cast_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro y _
  rw [Nat.cast_ite,Nat.cast_ite,← scaled_product E y hm,endpoint]
  simp only [terminal,coord_lt]
  rcases lt_trichotomy (y.val p₀) (y.val p₁) with h | h | h
  · simp [h,not_lt_of_ge h.le]
  · simp [h]
  · simp [h,not_lt_of_ge h.le]

#print axioms leaf_endpoint
#print axioms order_endpoint

/-- The factor m^r is explicit. Equality requires the signed sum to be
exactly zero, while a nonzero sum must dominate the possible tie error. -/
theorem signed_tests {m r X Y err : ℕ} {S : ℝ} (hm : 0 < m)
    (value : (m : ℝ)^r * S = (X : ℝ) - Y)
    (margin : S = 0 ∨ (err : ℝ) < (m : ℝ)^r * |S|) :
    resolves err X Y ∧ (X = Y ↔ S = 0) ∧ (X > Y ↔ S > 0) := by
  have pos : 0 < (m : ℝ)^r := pow_pos (Nat.cast_pos.mpr hm) _
  have eq : X = Y ↔ S = 0 := by
    rw [← Nat.cast_inj (R := ℝ), ← sub_eq_zero, ← value, mul_eq_zero]
    simp [pos.ne']
  have gt : X > Y ↔ S > 0 := by
    rw [gt_iff_lt, ← Nat.cast_lt (α := ℝ),← sub_pos,← value,mul_pos_iff_of_pos_left pos]
  refine ⟨?_,eq,gt⟩
  rcases margin with h|h
  · exact Or.inl (eq.mpr h)
  · rw [← abs_of_pos pos,← abs_mul,value,lt_abs] at h
    rcases h with h|h
    · right; left
      have hh : (Y : ℝ) + err < X := by linarith
      exact_mod_cast hh
    · right; right
      have hh : (X : ℝ) + err < Y := by linarith
      exact_mod_cast hh

theorem leaf_sum_tests (E : L → U → Prop) (covered : ∀ b, ∃ a, E a b)
    (hm : 0 < m) (p₀ p₁ : U)
    (large : let n := Fintype.card (L ⊕ U) + 1
             n^2 * m^(n-1) < m.choose n)
    (margin : let n := Fintype.card (L ⊕ U) + 1
              let S := interiorSum .leaf E m p₀ p₁
              S = 0 ∨ ((n^2 * m^(n-1) : ℕ) : ℝ) < (m : ℝ)^(Fintype.card L + 1) * |S|) :
    let n := Fintype.card (L ⊕ U) + 1
    let N (p : U) := Fintype.card (Ext (leaf (twoLevels E) (.inr p)) n)
    let S := interiorSum .leaf E m p₀ p₁
    (N p₁ = N p₀ ↔ S = 0) ∧ (N p₁ > N p₀ ↔ S > 0) := by
  obtain ⟨gap,eq,gt⟩ := signed_tests hm (leaf_endpoint E covered hm p₀ p₁) margin
  have t := leaf_tests E m p₀ p₁ large gap
  exact ⟨t.1.trans eq,t.2.trans gt⟩

theorem order_sum_tests (E : L → U → Prop) (covered : ∀ b, ∃ a, E a b)
    (hm : 0 < m) {p₀ p₁ : U} (diff : p₀ ≠ p₁)
    (large : let n := Fintype.card (L ⊕ U)
             n^2 * m^(n-1) < m.choose n)
    (margin : let n := Fintype.card (L ⊕ U)
              let S := interiorSum .order E m p₀ p₁
              S = 0 ∨ ((n^2 * m^(n-1) : ℕ) : ℝ) < (m : ℝ)^(Fintype.card L) * |S|) :
    let P := prob (twoLevels E) (.inr p₀) (.inr p₁)
    let S := interiorSum .order E m p₀ p₁
    (P = 1/2 ↔ S = 0) ∧ (P > 1/2 ↔ S > 0) := by
  obtain ⟨gap,eq,gt⟩ := signed_tests hm (order_endpoint E covered hm p₀ p₁) margin
  have t := before_tests E m diff large gap
  exact ⟨t.1.trans eq,t.2.trans gt⟩

#print axioms leaf_sum_tests
#print axioms order_sum_tests

end
end Study003.Orders
