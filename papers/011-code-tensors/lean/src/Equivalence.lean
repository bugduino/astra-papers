import Normalize

noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {R Q : Type} [Fintype R] [DecidableEq R] [Fintype Q] [DecidableEq Q] {r : ℕ}

namespace HalfCode
variable (C : HalfCode R Q r) {I : Finset R}

omit [Fintype Q] in
theorem contract_scale (u : I → Q → ℂ) (z : I → ℂ) :
    C.contract I (pure (fun i => z i • u i)) = (∏ i, z i) • C.contract I (pure u) := by
  ext1 a
  rw [contract,Pi.smul_apply,smul_eq_mul,contract,mul_sum]
  apply sum_congr rfl
  intro w _
  split
  · simp [pure,prod_mul_distrib]
  · simp

theorem unit_product (hi : I.card ≤ r) (u : I → Q → ℂ)
    (hu : ∀ i, mass (u i) = 1) :
    mass (C.contract I (pure u)) = (Fintype.card Q : ℝ)^(r-I.card) := by
  rw [C.contract_mass hi,pure_mass]
  simp [hu]

theorem normalized (hi : I.card ≤ r) (u : I → Q → ℂ) (hu : ∀ i, mass (u i) = 1) (a : ↥Iᶜ → Q) :
    ‖(unitScale (C.contract I (pure u)) • C.contract I (pure u)) a‖ =
      ‖C.contract I (pure u) a‖ / Real.sqrt ((Fintype.card Q : ℝ)^(r-I.card)) := by
  rw [Pi.smul_apply,smul_eq_mul,norm_mul,unitScale,C.unit_product hi u hu,norm_inv,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),div_eq_mul_inv,mul_comm]

/-- Every input row is separately normalized, and the reference can
choose a new phase at each entire surviving tuple. -/
def UnitFibers (I : Finset R) (D : Set (ArrayOn ↥Iᶜ Q)) (ε : ℝ) :=
  ∀ (u : I → Q → ℂ), (∀ i, mass (u i) = 1) →
    ∀ w x : ArrayOn ↥Iᶜ Q,
      (∀ a, ‖w a‖ = ‖C.contract I (pure u) a‖ /
        Real.sqrt ((Fintype.card Q : ℝ)^(r-I.card))) →
      mass w = 1 → mass x = 1 → x ∈ D → overlap w x ^ 2 ≤ ε

theorem unit_fibers_iff [Nonempty Q] (hi : I.card ≤ r)
    {D : Set (ArrayOn ↥Iᶜ Q)} (hd : ScalarStable D) (ε : ℝ) :
    C.UnitFibers I D ε ↔ ∀ (u : I → Q → ℂ) (x : ArrayOn ↥Iᶜ Q), x ∈ D →
        overlap (C.contract I (pure u)) x ^ 2 ≤
          ε * mass (C.contract I (pure u)) * mass x := by
  have E (u : I → Q → ℂ) (hu : ∀ i, mass (u i) = 1) :
      0 < mass (C.contract I (pure u)) := by
    rw [C.unit_product hi u hu]
    positivity
  constructor
  · intro test u x hx
    by_cases h : ∀ i, 0 < mass (u i)
    · let z := fun i => unitScale (u i)
      let v := fun i => z i • u i
      have hv : ∀ i, mass (v i) = 1 := fun i => unitScale_mass _ (h i)
      have th : UnitTest D (unitScale (C.contract I (pure v)) • C.contract I (pure v)) ε := by
        intro w y hw
        exact test v hv w y (fun a => (hw a).trans (C.normalized hi v hv a))
      have ht := (unit_iff hd (E v hv) ε).mp th x hx
      unfold v at ht
      rw [C.contract_scale] at ht
      have hz : (∏ i, z i) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => unitScale_pos _ (h i)
      apply unscale hz (one_ne_zero : (1:ℂ) ≠ 0)
      rw [one_smul]
      exact ht
    · push_neg at h
      obtain ⟨i,hiu⟩ := h
      have hv : mass (C.contract I (pure u)) = 0 := by
        rw [C.contract_mass hi,pure_mass,prod_eq_zero (mem_univ i)
          (le_antisymm hiu (mass_nn _)), mul_zero]
      exact (overlap_sq _ _).trans (by rw [hv,mul_zero])
  · intro H u hu w x hw
    apply (unit_iff hd (E u hu) ε).mpr (H u) w x
    exact fun a => (hw a).trans (C.normalized hi u hu a).symm

theorem exact_mixed_statement [Nonempty Q] (hi : I.card ≤ r) (s L K : ℕ) (ε : ℝ) :
    C.UnitFibers I (closure (Joined s L (Partitions K))) ε ↔
      ProjectedComparison C I s L K ε :=
  C.unit_fibers_iff hi (joined_stable s L K) ε

theorem exact_arithmetic_statement [Nonempty Q] (hi : I.card ≤ r) (s L : ℕ) (ε : ℝ) :
    C.UnitFibers I (closure {z | Arithmetic s L z}) ε ↔
    ∀ (u : I → Q → ℂ) (x : ArrayOn ↥Iᶜ Q), x ∈ closure {z | Arithmetic s L z} →
      overlap (C.contract I (pure u)) x ^ 2 ≤
        ε * mass (C.contract I (pure u)) * mass x :=
  C.unit_fibers_iff hi (arithmetic_stable s L) ε
end HalfCode
end Candidate
