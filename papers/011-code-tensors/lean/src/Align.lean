import SplitApply
noncomputable section
namespace Candidate
open Finset Mask
open scoped Classical ComplexConjugate
variable {R A : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A] {I : Finset R} {n r : ℕ}

def aligned (x : ℂ) : ℂ := if x=0 then 1 else x / (‖x‖:ℂ)
theorem aligned_norm (x : ℂ) : ‖aligned x‖ = 1 := by
  by_cases h : x=0
  · simp [aligned,h]
  · simp [aligned,h,norm_div,div_self (norm_ne_zero_iff.mpr h)]

theorem aligned_cross (x : ℂ) : conj (aligned x) * x = (‖x‖ : ℂ) := by
  by_cases h : x=0
  · simp [h]
  · rw [aligned,if_neg h,map_div₀,Complex.conj_ofReal,div_mul_eq_mul_div,
      mul_comm (conj x),Complex.mul_conj',sq]
    exact mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))

namespace Layout
variable (F : Layout I n r)
omit [DecidableEq A] in
theorem input_mass (x : ArrayOn ↥Iᶜ A) :
    mass (bare (F.asInput x)) = mass x := by
  rw [← F.split_mass x]
  exact Equiv.sum_comp (Equiv.prodComm _ _) (fun a => ‖F.splitArray x a‖^2)

theorem target_cross (C : HalfCode R A r) (z : ↥C.words → ℂ) (x : ArrayOn ↥Iᶜ A) :
    cross (bare (C.target (Equiv.refl (↥F.L → A)) z F.J)) (bare (F.asInput x)) =
      ∑ w, conj (z w) * x (C.read Iᶜ w) := by
  rw [cross]
  simp only [bare,HalfCode.target,Equiv.refl_apply,map_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single_of_mem (i.val ∘ F.J,C.read F.L i) (mem_univ _)]
  · simp only [and_self,if_true,asInput,HalfCode.read,F.split_read]
  · rintro ⟨b,y⟩ _ h
    have H : ¬ (C.read F.L i = y ∧ i.val ∘ F.J = b) :=
      fun q => h (Prod.ext q.2.symm q.1.symm)
    simp [H]

theorem target_align (C : HalfCode R A r) (x : ArrayOn ↥Iᶜ A)
    (w : ↥C.words → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ z : ↥C.words → ℂ, (∀ i, ‖z i‖ = w i) ∧
    ‖cross (bare (C.target (Equiv.refl (↥F.L → A)) z F.J)) (bare (F.asInput x))‖ =
    ∑ i, w i * ‖x (C.read Iᶜ i)‖ := by
  let z i := (w i : ℂ) * aligned (x (C.read Iᶜ i))
  refine ⟨z,fun i => ?_,?_⟩
  · simp [z,norm_mul,aligned_norm,abs_of_nonneg (hw i)]
  rw [F.target_cross]
  simp only [z,map_mul,Complex.conj_ofReal,mul_assoc,aligned_cross,← Complex.ofReal_mul,
    ← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs]
  exact abs_of_nonneg (sum_nonneg fun i _ => mul_nonneg (hw i) (norm_nonneg _))
end Layout
end Candidate
