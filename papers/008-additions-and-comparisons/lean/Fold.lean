import Echelon
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
namespace Astra
noncomputable section
open Classical Finset Module Submodule Polynomial Matrix
variable {K : Type} [Field K] {k t : ℕ}

lemma det_degree (A : Matrix (Fin k) (Fin k) K[X])
    (h : ∀ i j, (A i j).natDegree ≤ t) : A.det.natDegree ≤ k*t := by
  rw [Matrix.det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine (natDegree_mul_le).trans ?_
  have hh : (∏ i, A (σ i) i).natDegree ≤ k*t := by
    refine (natDegree_prod_le _ _).trans ?_
    simpa using sum_le_card_nsmul univ (fun i => (A (σ i) i).natDegree) t (fun i _ => h _ _)
  simpa using hh

lemma det_top (A : Matrix (Fin k) (Fin k) K[X]) (h : ∀ i j, (A i j).natDegree ≤ t) :
    A.det.coeff (k*t) = (Matrix.of fun i j => (A i j).coeff t).det := by
  rw [Matrix.det_apply,Polynomial.finset_sum_coeff,Matrix.det_apply]
  apply sum_congr rfl
  intro σ _
  rw [coeff_smul]
  have hh := coeff_prod_of_natDegree_le univ (fun i => A (σ i) i) t (fun _ _ => h _ _)
  simp only [card_univ,Fintype.card_fin] at hh
  rw [hh]
  rfl

/-- Shift the powers in each row to give every row the same top degree.
The shift only rescales that row at each evaluation. -/
def folded (γ : K) (v : Fin k → Fin t → K) (d : Fin k → Fin t) :
    Matrix (Fin k) (Fin k) K[X] := Matrix.of fun j i =>
  ∑ r : Fin t, C (v j r * (γ ^ (r : ℕ)) ^ (i : ℕ)) * X ^ ((t - (d j : ℕ)) + r.val)

lemma folded_degree (γ : K) {v : Fin k → Fin t → K} {d : Fin k → Fin t}
    (hv : ∀ j, Leading (v j) (d j)) (j i : Fin k) :
    (folded γ v d j i).natDegree ≤ t := by
  simp only [folded,Matrix.of_apply]
  apply natDegree_sum_le_of_forall_le
  intro r _
  by_cases h : d j < r
  · simp [(hv j).2 _ h]
  · exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

lemma folded_top (γ : K) (v : Fin k → Fin t → K) (d : Fin k → Fin t) (j i : Fin k) :
    (folded γ v d j i).coeff t = v j (d j) * (γ ^ (d j : ℕ)) ^ (i : ℕ) := by
  simp only [folded,Matrix.of_apply,Polynomial.finset_sum_coeff,coeff_C_mul_X_pow]
  rw [sum_eq_single (d j)]
  · rw [if_pos (by omega)]
  · intro r _ hn
    rw [if_neg (by omega)]
  · simp

theorem folded_ne_zero {γ : K} (hg : Function.Injective (fun j : Fin t => γ ^ j.val))
    {v : Fin k → Fin t → K} {d : Fin k → Fin t} (hd : Function.Injective d)
    (hv : ∀ j, Leading (v j) (d j)) : (folded γ v d).det ≠ 0 := by
  have hh : ((folded γ v d).det).coeff (k*t) ≠ 0 := by
    rw [det_top _ (folded_degree γ hv)]
    simp_rw [folded_top]
    change (Matrix.of fun j i => v j (d j) * (vandermonde
      (fun r => γ ^ (d r : ℕ))) j i).det ≠ 0
    rw [det_mul_column]
    exact mul_ne_zero (prod_ne_zero_iff.mpr (fun j _ => (hv j).1))
      (det_vandermonde_ne_zero_iff.mpr (hg.comp hd))
  intro e
  exact hh (by rw [e]; simp)

lemma folded_eval (γ : K) (v : Fin k → Fin t → K) (d : Fin k → Fin t)
    (j i : Fin k) (s : ℕ) :
    (folded γ v d j i).eval (γ^s) =
      (γ^s)^(t-(d j : ℕ)) * ∑ r : Fin t, γ^((s+i.val)*r.val) * v j r := by
  simp only [folded,Matrix.of_apply,eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X,mul_sum]
  apply sum_congr rfl
  intro r _
  rw [pow_add,← pow_mul,← pow_mul,← pow_mul]
  rw [Nat.add_mul,pow_add, Nat.mul_comm r.val i.val]
  ring

#print axioms folded_ne_zero
end
end Astra
