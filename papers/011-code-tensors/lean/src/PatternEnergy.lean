import WeightCut
import MaskedSigns
noncomputable section
namespace Candidate.Box
open Finset Filter
open scoped Classical ComplexConjugate

variable {A ι : Type} [Fintype A] [Fintype ι]

def pattern (z j : A → ℂ) (s : ι → Bool) (x : ι → A) :=
  ∏ i, if s i then z (x i) else j (x i)

omit [Fintype A] in
theorem expand (z j : A → ℂ) (x : ι → A) :
    (∏ i, (z (x i) + j (x i))) = ∑ s : ι → Bool, pattern z j s x := by
  let f (i : ι) (b : Bool) := if b then z (x i) else j (x i)
  have E := Fintype.prod_sum (κ := fun _ : ι => Bool) f
  simp only [Fintype.sum_bool] at E
  exact E

theorem pattern_cross (z j : A → ℂ) (s t : ι → Bool) :
    cross (pattern z j s) (pattern z j t) =
      ∏ i, cross (if s i then z else j) (if t i then z else j) := by
  unfold cross
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro x _
  simp only [pattern,map_prod,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  cases hs : s i <;> cases ht : t i <;> simp [hs,ht]

theorem pattern_orth {z j : A → ℂ} (e : cross z j = 0)
    {s t : ι → Bool} (h : s ≠ t) :
    cross (pattern z j s) (pattern z j t) = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have E : cross j z = 0 := by
    have H := congrArg (fun w : ℂ => conj w) e
    simpa [cross,mul_comm] using H
  rw [pattern_cross]
  apply prod_eq_zero (mem_univ i)
  cases hs : s i <;> cases ht : t i <;> simp_all

theorem pattern_mass (z j : A → ℂ) (s : ι → Bool) :
    mass (pattern z j s) = weight (mass z) (mass j) s := by
  apply Complex.ofReal_injective
  rw [← cross_self,pattern_cross,weight,Complex.ofReal_prod]
  apply prod_congr rfl
  intro i _
  cases hs : s i <;> simp [hs,cross_self]

theorem pattern_sum {z j : A → ℂ} (e : cross z j = 0) (T : Finset (ι → Bool)) :
    mass (fun x => ∑ s ∈ T, pattern z j s x) = ∑ s ∈ T, weight (mass z) (mass j) s := by
  have E := mass_orth (fun s : ↥T => pattern z j s.val)
    (fun s t h => pattern_orth e (fun he => h (Subtype.ext he)))
  simp only [pattern_mass] at E
  simp_rw [← Finset.sum_attach T,show T.attach = univ by ext; simp]
  exact E
end Candidate.Box
