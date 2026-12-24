import CollisionBudget
import EachBudget
noncomputable section
namespace Candidate.Mask
open Finset
open scoped Classical ComplexConjugate
variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ}

def live (ω : sample Q n) (x : labels Q n) := ∀ i, ω i (x i) ≠ 0
def kernel (p : Law) (ω : sample Q n) (x : labels Q n) :=
  ∏ i, conj (draw p (ω i (x i)))

def on (a : Fin 5) : ℝ := if a = 0 then 0 else 1

variable (p : Law)
theorem draw_norm (a : Fin 5) : ‖draw p a‖^2 = on a * p.θ⁻¹ := by
  have E : ‖p.u‖^2 = p.θ⁻¹ := by
    rw [Law.u,norm_inv,inv_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt p.pos.le]
  fin_cases a <;> simp [on,draw,E]

omit [Fintype Q] [DecidableEq Q] in
theorem not_live {ω : sample Q n} {x : labels Q n} (h : ¬ live ω x) :
    kernel p ω x = 0 := by
  unfold live at h
  push_neg at h
  obtain ⟨i,hi⟩ := h
  exact prod_eq_zero (mem_univ i) (by simp [hi,draw])

omit [Fintype Q] [DecidableEq Q] in
theorem live_prod (ω : sample Q n) (x : labels Q n) :
    (∏ i, on (ω i (x i))) = if live ω x then 1 else 0 := by
  split
  · rename_i h
    exact prod_eq_one fun i _ => if_neg (h i)
  · rename_i h
    unfold live at h
    push_neg at h
    obtain ⟨i,hi⟩ := h
    exact prod_eq_zero (mem_univ i) (if_pos hi)

omit [Fintype Q] [DecidableEq Q] in
theorem kernel_sq (ω : sample Q n) (x : labels Q n) :
    ‖kernel p ω x‖^2 = (if live ω x then 1 else 0) * (p.θ⁻¹)^n := by
  rw [kernel,norm_prod,← prod_pow]
  simp_rw [Complex.norm_conj,draw_norm]
  rw [prod_mul_distrib,live_prod,prod_const,card_univ,Fintype.card_fin]

theorem live_one (a b : Q) :
    ∑ ω : Q → Fin 5, prob p ω * ‖draw p (ω a)‖^2 * on (ω b) =
      if a=b then 1 else p.θ := by
  let f (i : Q) (v : Fin 5) := weight p v *
    (if i = a then ‖draw p v‖^2 else 1) * (if i = b then on v else 1)
  have E : ∑ ω : Q → Fin 5, prob p ω * ‖draw p (ω a)‖^2 * on (ω b) =
      ∏ i, ∑ v, f i v := by
    rw [Fintype.prod_sum]
    simp only [f,prod_mul_distrib,prob]
    simp
  have G (i : Q) : ∑ v, f i v = if i = b ∧ i ≠ a then p.θ else 1 := by
    have := p.pos
    by_cases h : i=a <;> by_cases k : i=b <;>
      simp [f,h,k,Fin.sum_univ_succ,draw_norm,on,weight] <;> field_simp
  rw [E]
  simp_rw [G]
  rw [prod_eq_single_of_mem b (mem_univ _)]
  · by_cases h : a=b <;> simp [h, Ne.symm,eq_comm]
  · intro j _ hj; simp [hj]
end Candidate.Mask
