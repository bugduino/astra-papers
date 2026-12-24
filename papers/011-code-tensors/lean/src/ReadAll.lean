import ReadNorm
import Mathlib.Tactic.FieldSimp
noncomputable section
namespace Candidate.HalfCode
open Finset
open scoped Classical
variable {R A : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A] {r : ℕ}
  (C : HalfCode R A r) {I S U V : Finset R}

variable {u : R → A → ℝ} {t : ℕ}

theorem wt_sq_all (h : I.card+t=r) (u : R → A → ℝ) :
    (∑ y, (C.wtRead u I Iᶜ y)^2) =
    (∏ i ∈ I, rowSq u i) * (Fintype.card A : ℝ)^t := by
  have inj := C.determines (C.enough I (by omega))
  let T := univ.image (C.read Iᶜ)
  have E : (∑ y, (C.wtRead u I Iᶜ y)^2) = ∑ y ∈ T, (C.wtRead u I Iᶜ y)^2 := by
    symm
    apply sum_subset (subset_univ _)
    intro y _ hy
    have H (w) : C.read Iᶜ w ≠ y := fun e => hy (mem_image.mpr ⟨_,mem_univ w,e⟩)
    simp [wtRead,H]
  rw [E,sum_image inj.injOn]
  have F := C.wt_total (fun i a => (u i a)^2) (show I.card ≤ r by omega)
  rw [show r-I.card = t by omega] at F
  simpa only [wtRead,inj.eq_iff,sum_ite_eq',mem_univ,if_true,prod_pow,rowSq] using F

variable [Nonempty A]
theorem marg_all (h : I.card+t=r) (u : R → A → ℝ) :
    C.margSq u I Iᶜ * (Fintype.card A : ℝ)^t = ∏ i ∈ I, rowSq u i := by
  simp only [margSq,margProb,div_pow]
  simp only [div_eq_mul_inv,← sum_mul,show r-I.card = t by omega]
  rw [C.wt_sq_all h]
  have pos : 0 < (Fintype.card A : ℝ)^t := by positivity
  field_simp
  ring

theorem marg_total (h : I.card ≤ r) (p : probRow u I) (S : Finset R) :
    (∑ y, C.margProb u I S y) = 1 := by
  simp only [margProb,wtRead,div_eq_mul_inv,← sum_mul]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, if_true]
  rw [C.wt_total u h,prod_eq_one (fun i hi => (p i hi).2),one_mul,
      mul_inv_cancel₀ (by positivity)]
end Candidate.HalfCode
