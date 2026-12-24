import Gram

/-! A projection on one letter, expressed using the same Frobenius mass
as in the estimate for the adaptive history. -/
noncomputable section
namespace Candidate
open Finset
open scoped ComplexConjugate Classical
variable {Q A : Type} [Fintype Q] [Fintype A]

theorem letter_diff (x y z : Q → ℂ) : cross x (y-z) = cross x y - cross x z := by
  simp [cross,mul_sub,sum_sub_distrib]

theorem letter_scale (x y : Q → ℂ) (c : ℂ) : cross x (c • y) = c * cross x y := by
  rw [cross_adjoint, cross_smul, map_mul,starRingEnd_self_apply,← cross_adjoint]

theorem letter_positive {x : Q → ℂ} (h : x ≠ 0) : 0 < mass x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  change x i ≠ 0 at hi
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ _,pow_pos (norm_pos_iff.mpr hi) 2⟩

namespace Letter
def act (D : Q × Q → ℂ) (x : Q → ℂ) (i : Q) := ∑ j, D (i,j) * x j

def IsProj (D : Q × Q → ℂ) := ∀ x y, cross (act D x) (y - act D y) = 0

def projector (D : Q × Q → ℂ) (hD : IsProj D) : Reject (Q × A) where
  cut := onLetters D
  orth x y := by
    simp only [cross,Fintype.sum_prod_type,Pi.sub_apply]
    rw [sum_comm]
    exact sum_eq_zero fun a _ => hD (fun i => x (i,a)) (fun i => y (i,a))

omit [Fintype A] in
theorem fixes_scaled {D : Q × Q → ℂ} {x : Q → ℂ} (h : act D x = x) (a : A → ℂ) :
    onLetters D (fun p => x p.1 * a p.2) = fun p => x p.1 * a p.2 := by
  funext p
  simp only [onLetters,← mul_assoc,← sum_mul]
  exact congrArg (· * a p.2) (congrFun h p.1)

theorem trace_mass {D : Q × Q → ℂ} (hD : IsProj D) :
    (mass D : ℂ) = ∑ j, D (j,j) := by
  have E (j : Q) : (mass (fun i => D (i,j)) : ℂ) = D (j,j) := by
    let x := fun i => if i = j then (1:ℂ) else 0
    have hc : act D x = fun i => D (i,j) := by funext i; simp [act,x]
    have h := hD x x
    rw [hc,letter_diff,cross_self,sub_eq_zero] at h
    have H := congrArg (starRingEnd ℂ) h
    rw [← cross_adjoint,Complex.conj_ofReal] at H
    simpa [cross,x] using H.symm
  simp only [mass,Fintype.sum_prod_type,Complex.ofReal_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by simpa only [mass,Complex.ofReal_sum] using E j

def addOne (D : Q × Q → ℂ) (u : Q → ℂ) (p : Q × Q) :=
  D p + conj (u p.2) / (mass u : ℂ) * u p.1

theorem addOne_act (D : Q × Q → ℂ) (u x : Q → ℂ) :
    act (addOne D u) x = act D x + (cross u x / (mass u : ℂ)) • u := by
  funext i
  simp only [act,addOne,add_mul,sum_add_distrib,Pi.add_apply,Pi.smul_apply,smul_eq_mul,cross,
    div_eq_mul_inv,sum_mul]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

end Letter
end Candidate
