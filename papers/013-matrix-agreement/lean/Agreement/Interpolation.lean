import Agreement.Channels
import Mathlib.LinearAlgebra.Lagrange

namespace Agreement
noncomputable section
open Finset Module
open scoped Classical Polynomial
variable {F V : Type} [Field F] [Ring V] [Algebra F V] {r t : ℕ}

def weight (a : Fin r → F) (x : F) (i : Fin r) :=
  (Lagrange.basis univ a i).eval x

def codeAt (a : Fin r → F) (x : F) (A : Fin r → V) : V :=
  ∑ i, weight a x i • A i

theorem node_value (a : Fin r → F) (ha : Function.Injective a) (A : Fin r → V) (i : Fin r) :
    codeAt a (a i) A = A i := by
  unfold codeAt weight
  rw [sum_eq_single i]
  · rw [Lagrange.eval_basis_self ha.injOn (mem_univ i),one_smul]
  · intro j _ hji
    rw [Lagrange.eval_basis_of_ne hji (mem_univ i),zero_smul]
  · simp

theorem reproduce (u : Fin t → F) (hu : Function.Injective u) (x : F) (p : F[X])
    (hp : p.natDegree < t) :
    ∑ j, weight u x j * p.eval (u j) = p.eval x := by
  have he : p.degree < ↑(univ : Finset (Fin t)).card := by
    rw [card_univ,Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast hp)
  have he' := congrArg (Polynomial.eval x) (Lagrange.eq_interpolate hu.injOn he)
  rw [Lagrange.interpolate_apply,Polynomial.eval_finset_sum] at he'
  refine Eq.trans ?_ he'.symm
  exact sum_congr rfl fun j _ => by rw [Polynomial.eval_mul,Polynomial.eval_C,mul_comm];rfl

theorem weight_identity (a : Fin r → F) (ha : Function.Injective a)
    (u : Fin t → F) (hu : Function.Injective u) (ht : 2*r-1 ≤ t) (x : F) (i k : Fin r) :
    ∑ j, weight u x j * (weight a (u j) i * weight a (u j) k) =
      weight a x i * weight a x k := by
  let p := Lagrange.basis univ a i
  let q := Lagrange.basis univ a k
  have hd : (p*q).natDegree < t := by
    apply lt_of_le_of_lt Polynomial.natDegree_mul_le
    unfold p q
    rw [Lagrange.natDegree_basis ha.injOn (mem_univ i),
      Lagrange.natDegree_basis ha.injOn (mem_univ k),card_univ,Fintype.card_fin]
    have hi := i.isLt
    omega
  simpa only [Polynomial.eval_mul] using reproduce u hu x (p*q) hd

theorem product_expand (a : Fin r → F) (x : F) (A B : Fin r → V) :
    codeAt a x A * codeAt a x B =
      ∑ i, ∑ k, (weight a x i * weight a x k) • (A i * B k) := by
  unfold codeAt
  rw [sum_mul]
  simp only [mul_sum,smul_mul_assoc,mul_smul_comm,smul_smul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by rw [mul_comm (weight a x k)]

/-- Every responding set with at least 2r−1 distinct nodes suffices.
The input block products may be noncommutative. -/
theorem interpolate_products (a : Fin r → F) (ha : Function.Injective a)
    (u : Fin t → F) (hu : Function.Injective u) (ht : 2*r-1 ≤ t)
    (A B : Fin r → V) (i : Fin r) :
    codeAt u (a i) (fun j => codeAt a (u j) A * codeAt a (u j) B) = A i * B i := by
  have h (x : F) :
      codeAt u x (fun j => codeAt a (u j) A * codeAt a (u j) B) =
        codeAt a x A * codeAt a x B := by
    unfold codeAt
    change (∑ j, weight u x j • (codeAt a (u j) A * codeAt a (u j) B)) = codeAt a x A * codeAt a x B
    simp_rw [product_expand,Finset.smul_sum,smul_smul]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_smul,weight_identity a ha u hu ht]
  rw [h,node_value a ha A i,node_value a ha B i]

def codeMap (u : Fin t → F) (x : F) : (Fin t → V) →ₗ[F] V where
  toFun := codeAt u x
  map_add' := by intro A B; simp [codeAt,smul_add,sum_add_distrib]
  map_smul' := by
    intro c A
    simp only [codeAt,Pi.smul_apply,RingHom.id_apply,Finset.smul_sum]
    exact sum_congr rfl fun i _ => smul_comm _ _ _
end
end Agreement
