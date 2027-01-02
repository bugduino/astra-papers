import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.GCongr
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Data.Complex.Basic

import Mathlib.Data.ZMod.Basic

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Group.Torsion
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
namespace Study025
noncomputable section
open Finset
open scoped Classical


open Matrix

open Module

variable {I J R S : Type*}
section Maps
variable {K E F : Type*} [Field K] [AddCommGroup E] [AddCommGroup F] [Module K E]
    [Module K F] [FiniteDimensional K E] [FiniteDimensional K F]

def graphLabel (f : I → E →ₗ[K] F) (A : Finset I) : Submodule K (E × F) where
  carrier := {z | ∀ i ∈ A, f i z.1 = z.2}
  zero_mem' := fun i _ => map_zero (f i)
  add_mem' := by
    intro x y hx hy i hi
    change f i (x.1+y.1) = x.2+y.2
    rw [map_add,hx i hi,hy i hi]
  smul_mem' := by
    intro c x hx i hi
    change f i (c • x.1) = c • x.2
    rw [map_smul,hx i hi]

omit [FiniteDimensional K E] [FiniteDimensional K F] in
theorem sameInputs (f : I → E →ₗ[K] F) (A : Finset I) (hn : A.Nonempty) :
    finrank K ((graphLabel f A).map (LinearMap.fst K E F)) = finrank K (graphLabel f A) := by
  let L := (LinearMap.fst K E F).domRestrict (graphLabel f A)
  have he : Function.Injective L := by
    obtain ⟨i,hi⟩ := hn
    intro x y h
    change x.val.1 = y.val.1 at h
    apply Subtype.ext
    apply Prod.ext h
    rw [←x.prop i hi,←y.prop i hi,h]
  have hr := LinearMap.finrank_range_of_inj he
  unfold L at hr
  rwa [LinearMap.range_domRestrict] at hr

theorem graphDrop (f : I → E →ₗ[K] F) (A B : Finset I)
    (h : graphLabel f A ≠ graphLabel f B) :
    finrank K (graphLabel f (A ∪ B)) < finrank K (graphLabel f A) ∨
    finrank K (graphLabel f (A ∪ B)) < finrank K (graphLabel f B) := by
  have ha : graphLabel f (A ∪ B) ≤ graphLabel f A :=
    fun _ hz i hi => hz i (mem_union_left _ hi)
  have hb : graphLabel f (A ∪ B) ≤ graphLabel f B :=
    fun _ hz i hi => hz i (mem_union_right _ hi)
  rcases ha.eq_or_lt with he|hl
  · right
    apply Submodule.finrank_lt_finrank_of_lt
    exact lt_of_le_of_ne hb (fun he' => h (he.symm.trans he'))
  · exact Or.inl (Submodule.finrank_lt_finrank_of_lt hl)

theorem oneBatchLoss (p n k w : ℕ) (h : k < n) :
    (2:ℕ)^w * 2^(w*(k+p)) ≤ 2^(w*(n+p)) := by
  rw [←pow_add]
  rw [show w+w*(k+p) = w*((k+1)+p) by ring]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.add_le_add_right h _))
end Maps

/-- Volume of the exceptional small fibers with a fixed miss probability on each leaf. -/
theorem leafPayment [Fintype I] (v t : I → ℝ) (q b u : ℝ)
    (h : ∀ i, t i ≤ q*b*v i) (hp : 0 ≤ q*b) (hs : ∑ i, v i ≤ u) :
    ∑ i, t i ≤ q*b*u := by
  have he := Finset.sum_le_sum (s:=univ) (fun i _ => h i)
  rw [←mul_sum] at he
  exact he.trans (mul_le_mul_of_nonneg_left hs hp)


/-- The transformation comparing the two branches for equal graph labels. -/
theorem balancedRatio (a t : ℝ) (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ 1) :
    (1+t)^2 * a ≤ (1+a)^2 * t := by
  have h : a*t ≤ 1 := (mul_le_of_le_one_right ha ht).trans (hat.trans ht)
  nlinarith [mul_nonneg (sub_nonneg.mpr hat) (sub_nonneg.mpr h)]

theorem powerRatio (a t : ℝ) (p : ℕ) (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ 1) :
    ((1+t)^p)^2 * a^p ≤ ((1+a)^p)^2 * t^p := by
  have e := pow_le_pow_left₀ (by positivity) (balancedRatio a t ha hat ht) p
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 2 p, pow_mul, pow_mul] at e
  exact e

/-- Aggregate edges after the conditional entropy estimate. -/
theorem aggregate [Fintype I] (w B q : I → ℝ) (d m W L z δ ρ : ℝ)
    (hd : m ≤ 2*d) (hw : 0 ≤ W) (hρ : 0 ≤ ρ) (hdlt : 0 ≤ δ)
    (hl : 0 < L*z)
    (hB : ∀ i, B i ≤ ρ*w i + 2*ρ/(L*z)*q i)
    (hs : ∑ i, w i = d*W) (he : ∑ i, q i ≤ δ*m*W) :
    ∑ i, B i ≤ ρ*(1+4*δ/(L*z))*d*W := by
  have h := Finset.sum_le_sum (s:=univ) (fun i _ => hB i)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hs] at h
  have he' : ∑ i, q i ≤ δ*(2*d)*W := he.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hdlt) hw)
  refine h.trans ((add_le_add (le_refl _) (mul_le_mul_of_nonneg_left he'
    (show 0 ≤ 2*ρ/(L*z) by positivity))).trans ?_)
  exact le_of_eq (by ring)

/-- Iterating the conditional estimate after expectation. -/
theorem iterateWeight (W : ℕ → ℝ) (u : ℝ) (t : ℕ) (hu : 0 ≤ u)
    (h : ∀ i < t, W (i+1) ≤ u * W i) : W t ≤ u^t * W 0 := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    exact (h k (Nat.lt_succ_self k)).trans (mul_le_mul_of_nonneg_left
      (ih fun i hi => h i (by omega)) hu)

/-- If a miss forces agreement, compare the cost event to the independent test. -/
theorem missBound (mass q low high test : ℝ) (hq : 0 < q)
    (hmiss : mass * q ≤ test) (htest : test ≤ low + high) :
    mass ≤ (low + high) / q :=
  (le_div_iff₀ hq).mpr (hmiss.trans htest)

/-- Keeping the miss factor on the small-fiber term is essential. -/
theorem decoderBound (mass q small low high : ℝ) (hq : 0 < q)
    (h : mass*q ≤ q*small + low + high) :
    mass ≤ small + (low+high)/q := by
  rw [← sub_le_iff_le_add', le_div_iff₀ hq]
  nlinarith

/-- For powers of two the baseline contraction parameters are rational. -/
theorem baseline :
    (2:ℝ) * ((1+1/16)/2)^2 ≤ 3/4 ∧
    (3:ℝ)/4 * (1+4*(1/512)/(8*(1/256))) = 15/16 := by norm_num

/-- A fixed sufficiently large batch permits the half threshold. -/
theorem halfBase (e : ℝ) (he : 0 < e) (h : e ≤ 1/2) (p : ℕ) (hp : 9 ≤ (p:ℝ)*e) :
    4*((1+e/8)/2)^p ≤ ((1+e/2)/2)^p := by
  have h1 : (4:ℝ) ≤ (1+e/3)^p := by
    have H := one_add_mul_le_pow (show (-2:ℝ) ≤ e/3 by linarith) p
    linarith
  have h2 : (1+e/3)*((1+e/8)/2) ≤ (1+e/2)/2 := by nlinarith
  apply (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ ((1+e/8)/2)^p)).trans
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h2 p

/-- Charged ones and an equal total number of ones determine the entire word. -/
theorem weightCertificate (A B : Finset I) (h : A ⊆ B) (e : A.card = B.card) : A = B :=
  Finset.eq_of_subset_of_card_le h e.ge

/-- For a fixed integer width, all columns must belong to the common domain. -/
theorem batchCount (n w : ℕ) (D : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Nat.card (Fin w → D) = 2^(w * finrank (ZMod 2) D) := by
  classical
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin w), Fintype.card_fin, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, ← pow_mul, mul_comm]

/-- At each fixed set of hidden bits, bound the small-fiber mass
    inside one leaf by counting the patterns of visible bits. -/
theorem smallPatterns (U : Finset I) (l : I → ℕ) (a t v : ℝ)
    (ht : 0 < t) (ha : 0 ≤ a) (hv : (U.card : ℝ) * t ≤ v) :
    (∑ i ∈ U, if (l i : ℝ) < t*a then (l i : ℝ) else 0) ≤ a*v := by
  calc
    _ ≤ ∑ _i ∈ U, t*a := by
      apply Finset.sum_le_sum
      intro i _
      split
      · exact le_of_lt (by assumption)
      · positivity
    _ = a * ((U.card : ℝ) * t) := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hv ha

/-- Distinct paths occupy disjoint ambient sets. -/
theorem ambientVolume {V : Type*} [Fintype I] [Fintype V] (L : I → Finset V)
    (h : Pairwise (fun i j => Disjoint (L i) (L j))) :
    ∑ i, (L i).card ≤ Fintype.card V := by
  classical
  rw [← card_biUnion (s:=univ) (t:=L) (fun i _ j _ hij => h hij)]
  exact card_le_univ _

end
end Study025
