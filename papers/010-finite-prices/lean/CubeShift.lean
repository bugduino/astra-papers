import Ports
import CubeMean
namespace Astra.Walk
noncomputable section
open Classical Finset
variable {n d : ℕ}

def shift (v : Fin d → Cube n) : Net (Cube n) (Fin d) where
  toFun x := (x.1+v x.2,x.2)
  invFun x := (x.1+v x.2,x.2)
  left_inv := by intro x; simp [add_assoc,cancel]
  right_inv := by intro x; simp [add_assoc,cancel]

def bias (v : Fin d → Cube n) (u : Cube n) := av fun j => char u (v j)

lemma eigen (v : Fin d → Cube n) (f : Cube n → ℝ) (u : Cube n) :
    coeff (step (shift v) f) u = bias v u * coeff f u := by
  let F (i : Cube n) (j : Fin d) := char u i * f (i+v j)
  have he (j : Fin d) : av (fun i => F i j) = char u (v j) * coeff f u := by
    rw [← change (Equiv.addRight (v j)) (fun i => F i j),coeff,← scale]
    simp only [F,Equiv.coe_addRight,action,add_assoc,cancel,add_zero,mul_left_comm,mul_comm,mul_assoc]
  change av (fun i => char u i * av (fun j => f (i+v j))) = _
  simp only [← scale]
  rw [swap F]
  simp_rw [he]
  unfold bias
  simp only [mul_comm _ (coeff _ _),scale]

lemma shift_gap (v : Fin d → Cube n) (hb : ∀ u, u ≠ 0 → |bias v u| ≤ 1/100) :
    Gap (shift v) (1/100) := by
  intro f hf
  rw [parseval,parseval f,mul_sum]
  apply sum_le_sum
  intro u _
  rw [eigen,mul_pow]
  by_cases hu : u = 0
  · subst u
    simp [coeff,hf]
  · have hh := pow_le_pow_left₀ (abs_nonneg _) (hb _ hu) 2
    rw [sq_abs] at hh
    exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)
end
end Astra.Walk
