import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Rank
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity


namespace Agreement
noncomputable section
open Finset Module
open scoped Classical

section Graph
variable {F I V Y : Type} [Field F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] [AddCommGroup Y] [Module F Y]

/-- Difference space of any finite collection of lifted points. -/
def differences (F : Type) [Field F] [Module F V] (v : I → V) (s : Finset I) :
    Submodule F V :=
  Submodule.span F {u | ∃ i ∈ s, ∃ j ∈ s, v i - v j = u}

omit [FiniteDimensional F V] in
theorem smaller {s t : Finset I} (v : I → V) (h : t ⊆ s) :
    differences F v t ≤ differences F v s := by
  apply Submodule.span_mono
  rintro _ ⟨i,hi,j,hj,rfl⟩
  exact ⟨i,h hi,j,h hj,rfl⟩

omit [FiniteDimensional F V] in
theorem fiber_kernel {t : Finset I} (v : I → V) (L : V →ₗ[F] Y) (b : Y)
    (h : ∀ i ∈ t, L (v i) = b) :
    differences F v t ≤ LinearMap.ker L := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,j,hj,rfl⟩
  change L (v i - v j) = 0
  rw [map_sub, h i hi, h j hj, sub_self]

theorem fiber_drop {s t : Finset I} (v : I → V) (L : V →ₗ[F] Y) (b : Y)
    (ht : t ⊆ s) (h : ∀ i ∈ t, L (v i) = b) :
    finrank F (LinearMap.range (L.domRestrict (differences F v s))) +
      finrank F (differences F v t) ≤ finrank F (differences F v s) := by
  let U := differences F v s
  let M := L.domRestrict U
  have H : differences F v t ≤ (LinearMap.ker M).map U.subtype := by
    intro x hx
    exact ⟨⟨x,smaller v ht hx⟩, fiber_kernel v L b h hx, rfl⟩
  have K := Submodule.finrank_mono H
  rw [Submodule.finrank_map_subtype_eq] at K
  exact (Nat.add_le_add_left K _).trans M.finrank_range_add_finrank_ker.le

/-- Minimize dimension plus a penalty. All relatively inexpensive constant
fibers give small rank on the SAME difference space. Application to
logarithmic loss is in the written argument. -/
theorem select (v : I → V) (s : Finset I) (hs : s.Nonempty)
    (loss : Finset I → ℝ) (c : ℝ) :
    ∃ t : Finset I, t ⊆ s ∧ t.Nonempty ∧
      c * (loss t - loss s) ≤ (finrank F V : ℝ) ∧
      ∀ (u : Finset I), u ⊆ t → u.Nonempty →
      ∀ (L : V →ₗ[F] Y) (b : Y), (∀ i ∈ u, L (v i) = b) →
      (finrank F (LinearMap.range (L.domRestrict (differences F v t))) : ℝ) ≤ c * (loss u - loss t) := by
  let pool := s.powerset.filter Finset.Nonempty
  have mem (r : Finset I) : r ∈ pool ↔ r ⊆ s ∧ r.Nonempty := by
    simp [pool]
  have start : s ∈ pool := (mem s).mpr ⟨by exact fun _ h => h, hs⟩
  let score (r : Finset I) := (finrank F (differences F v r) : ℝ) + c * loss r
  obtain ⟨t,ht,best⟩ := Finset.exists_min_image pool score ⟨s,start⟩
  obtain ⟨hsub,hn⟩ := (mem t).mp ht
  refine ⟨t,hsub,hn,?_,?_⟩
  · have H := best s start
    have Hs : (finrank F (differences F v s) : ℝ) ≤ finrank F V := by
      exact_mod_cast (differences F v s).finrank_le
    have Ht : (0 : ℝ) ≤ finrank F (differences F v t) := by positivity
    unfold score at H
    linarith
  · intro u hu un L b h
    have H := best u ((mem u).mpr ⟨fun _ h' => hsub (hu h'),un⟩)
    unfold score at H
    have K := fiber_drop v L b hu h
    have Kr : (finrank F (LinearMap.range (L.domRestrict (differences F v t))) : ℝ)
        + finrank F (differences F v u) ≤ finrank F (differences F v t) := by
      exact_mod_cast K
    linarith only [H, Kr]

theorem section_rank {X : Type} [AddCommGroup X] [Module F X] (U : Submodule F V)
    (L : V →ₗ[F] Y) (s : X →ₗ[F] U) :
    finrank F (LinearMap.range ((L.domRestrict U).comp s)) ≤
      finrank F (LinearMap.range (L.domRestrict U)) :=
  Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)


/-- Expand each basis error only in a basis of its own range.
The two coefficient functions will give two separate linear forms. -/
theorem repair {J X : Type} [Fintype J] [AddCommGroup X] [Module F X]
    [FiniteDimensional F X] (E : J → X →ₗ[F] Y) (u : J → F) (x : X) :
    (∑ j, u j • E j x) =
    ∑ j, ∑ k : Fin (finrank F (LinearMap.range (E j))),
      (u j * (Module.finBasis F (LinearMap.range (E j))).repr ((E j).rangeRestrict x) k) •
      ((Module.finBasis F (LinearMap.range (E j)) k).val) := by
  apply Finset.sum_congr rfl
  intro j _
  let M := LinearMap.range (E j)
  let b := Module.finBasis F M
  have H := congrArg M.subtype (b.sum_repr ((E j).rangeRestrict x))
  rw [map_sum] at H
  simp only [map_smul] at H
  have h := congrArg (fun y : Y => u j • y) H.symm
  simp only [Finset.smul_sum, smul_smul] at h
  exact h

theorem error_count {J X : Type} [Fintype J] [AddCommGroup X] [Module F X]
    (E : J → X →ₗ[F] Y) (B : ℝ)
    (bound : ∀ j, (finrank F (LinearMap.range (E j)) : ℝ) ≤ B) :
    (∑ j, (finrank F (LinearMap.range (E j)) : ℝ)) ≤ Fintype.card J * B := by
  have H := sum_le_sum (s := univ) (fun j _ => bound j)
  simpa only [sum_const,card_univ,nsmul_eq_mul] using H

end Graph

theorem degree_mass (a r w : ℝ) (hw : 0 ≤ w) (h : r / 2 ≤ a)
    (hu : a ≤ w + (1 - w) * (r / 4)) (hr : 0 ≤ r) : r / 4 ≤ w := by
  nlinarith only [h, hu, mul_nonneg hw hr]

theorem rank_margin (s h k : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hk : 1 + s - s^2/128 ≤ h + k) :
    1 - k + s/2 + s/4 - h ≤ -s/8 := by
  nlinarith

theorem data_loss (a d s : ℝ) (hd : 0 ≤ d) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (ha : a ≤ s^2*d/1024) : 2*a+s*d/128 ≤ s*d/100 := by
  nlinarith only [ha, mul_nonneg hs hd, mul_le_mul_of_nonneg_right
    (show s^2 ≤ s by nlinarith) hd]

theorem first_translates (s n j : ℝ) (hs : 0 < s) (hn : 64 ≤ s*n) (hn2 : 64 ≤ n)
    (hj : 3 ≤ j*s) (hj' : j*s ≤ 4) :
    3 ≤ (j*(99*s/100)-2)*n - 7*j := by
  have hp : 0 < n := pos_of_mul_pos_right (show 0 < s*n by linarith) hs.le
  have H : 16*j ≤ n := le_of_mul_le_mul_left (by nlinarith) hs
  nlinarith only [mul_le_mul_of_nonneg_right hj hp.le, H, hn2]

theorem later_translates (n : ℝ) (hn : 96 ≤ n) :
    3 ≤ (3*(1-3*(4/50 : ℝ))-2)*n - 7*3 := by linarith

theorem restoration_loss (s j : ℝ) (h : j*s ≤ 4) :
    3*j*(s/50) ≤ 6/25 := by linarith

theorem projected_exponent (r b n s : ℝ) (hs : 0 ≤ s) (h : r+b-n ≤ s) :
    r*b ≤ n*s + (r-s)*(b-s) := by
  nlinarith only [mul_nonneg hs (sub_nonneg.mpr h)]

theorem aggregate_rank {ι : Type} [Fintype ι] (g s : ι → ℝ)
    (n r t : ℝ) (h : ∀ i, g i ≤ r - s i)
    (hc : (Fintype.card ι : ℝ) = n) (ht : t = ∑ i, g i) :
    t ≤ n*r - ∑ i, s i := by
  rw [ht]
  have H := sum_le_sum (s := univ) (fun i _ => h i)
  simpa only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hc] using H

theorem translate_power (n r h j : ℝ)
    (hr : 1 ≤ r) (ht : 3 ≤ (j*h-2)*n - 7*j) :
    2*n*r-r^2+7*j*r-j*h*n*r ≤ -4*r := by
  nlinarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ r by linarith),
    mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ r by linarith)]


/-- The actual matrix identity used for each restoration. -/
theorem restore_trace {F J N : Type} [Field F] [Fintype J] [Fintype N]
    (P Q B : J → Matrix N N F) (A X Z : Matrix N N F)
    (ha : A = ∑ i, P i * B i * Q i) :
    Matrix.trace (A * X * Z) =
      ∑ i, Matrix.trace (B i * (Q i * X) * (Z * P i)) := by
  rw [ha, Finset.sum_mul, Finset.sum_mul, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (P i)]
  simp only [Matrix.mul_assoc]

theorem mixed_gate {F : Type} [Field F] (u v u' v' : F) :
    (u+v)*(u'+v') = u*u'+v*v'+u*v'+u'*v := by ring

/-- Two steps in the cost estimate, with the dimension and copy budgets
expressed after clearing denominators. -/
theorem count_products (s a w d b j : ℝ)
    (hs : 0 < s) (hs' : s ≤ 1) (ha : 1 ≤ a) (hw : 0 ≤ w)
    (hd : s*d ≤ 4*w) (hb : b*s = 128*a*(d+w))
    (hj : 0 ≤ j) (hj' : j*s ≤ 4) :
    s^2*(w+b) ≤ 641*a*w ∧ s^3*(9*j*(w+b)) ≤ 24000*a*w := by
  have h0 : 0 ≤ a := by linarith
  have h1 : s*(d+w) ≤ 5*w := by
    nlinarith only [hd, mul_le_mul_of_nonneg_right hs' hw]
  have h2 : s^2*w ≤ a*w :=
    mul_le_mul_of_nonneg_right (by nlinarith) hw
  have h3 : s^2*(w+b) ≤ 641*a*w := by
    nlinarith only [h2, congrArg (fun x => s*x) hb, mul_le_mul_of_nonneg_left h1 h0]
  refine ⟨h3,?_⟩
  nlinarith only [mul_le_mul_of_nonneg_left h3 (mul_nonneg hj hs.le),
    mul_le_mul_of_nonneg_right hj' (mul_nonneg h0 hw), mul_nonneg h0 hw]

end
end Agreement
#print axioms Agreement.smaller
#print axioms Agreement.fiber_kernel
#print axioms Agreement.fiber_drop
#print axioms Agreement.select
#print axioms Agreement.section_rank
#print axioms Agreement.repair
#print axioms Agreement.error_count
#print axioms Agreement.degree_mass
#print axioms Agreement.rank_margin
#print axioms Agreement.data_loss
#print axioms Agreement.first_translates
#print axioms Agreement.later_translates
#print axioms Agreement.restoration_loss
#print axioms Agreement.projected_exponent
#print axioms Agreement.aggregate_rank
#print axioms Agreement.translate_power
#print axioms Agreement.restore_trace
#print axioms Agreement.mixed_gate
#print axioms Agreement.count_products
