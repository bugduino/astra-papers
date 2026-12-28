import Rectangle
import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Uniform permutations as a spread law on bipartite matchings. -/
noncomputable section
namespace Comparison
open Finset Equiv Frag Real
open scoped Classical

variable {X : Type} [Fintype X]

def Law.uniform (X : Type) [Fintype X] [Nonempty X] : Law X where
  wt _ := (Fintype.card X : ℝ)⁻¹
  nn _ := by positivity
  total := by simp [Fintype.card_ne_zero]

theorem uniform_mass [Nonempty X] (U : X → Prop) [DecidablePred U] :
    mass (Law.uniform X).wt U = ((univ.filter U).card:ℝ) / Fintype.card X := by
  simp [mass,← sum_filter,Law.uniform,div_eq_mul_inv]

namespace Matching

theorem factorial_bound (n j : ℕ) (hj : j ≤ n) :
    ((n-j).factorial:ℝ) * ((n:ℝ)/Real.exp 1)^j ≤ n.factorial := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      have h := ih n (by omega)
      have hh : (((n:ℝ)+1)/Real.exp 1)^j ≤ ((n:ℝ)/Real.exp 1)^j * Real.exp 1 := by
        by_cases hn : n = 0
        · subst n
          have : j = 0 := by omega
          simp [this, Real.one_le_exp_iff]
        have hp : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
        have h1 : (((n:ℝ)+1)/Real.exp 1) ≤ (n/Real.exp 1)*Real.exp (1/n) := by
          calc
            _ = (n/Real.exp 1)*(1/n+1) := by field_simp; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)
        have h2 : (j:ℝ)*(1/n) ≤ 1 := by
          rw [← mul_div_assoc,mul_one,div_le_iff₀ hp,one_mul]
          exact_mod_cast (show j ≤ n by omega)
        apply le_trans (pow_le_pow_left₀ (by positivity) h1 j)
        rw [mul_pow,← Real.exp_nat_mul]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) (by positivity)
      rw [Nat.succ_sub_succ_eq_sub,Nat.factorial_succ n,Nat.cast_mul,Nat.cast_succ,pow_succ]
      calc
        _ ≤ ((n-j).factorial:ℝ) * (((n:ℝ)/Real.exp 1)^j * Real.exp 1 *
              (((n:ℝ)+1)/Real.exp 1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (by positivity)) (by positivity)
        _ = ((n:ℝ)+1) * (((n-j).factorial:ℝ) * ((n:ℝ)/Real.exp 1)^j) := by
            field_simp
            ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

variable {n : ℕ}

def permEdges (σ : Perm (Fin n)) : Finset (Fin n × Fin n) :=
  univ.image fun i => (i,σ i)

theorem mem_perm {σ : Perm (Fin n)} {a : Fin n × Fin n} :
    a ∈ permEdges σ ↔ σ a.1 = a.2 := by
  rcases a with ⟨i,j⟩
  simp [permEdges]

/-- Divide each extension on the left by one fixed extension.
The resulting permutations have support off the specified rows. -/
theorem count_extensions (T : Finset (Fin n × Fin n)) (τ : Perm (Fin n))
    (hτ : T ⊆ permEdges τ) :
    (univ.filter fun σ : Perm (Fin n) => T ⊆ permEdges σ).card ≤ (n-T.card).factorial ∧
    T.card ≤ n := by
  let U := T.image Prod.fst
  have he : U.card = T.card := by
    refine card_image_iff.mpr fun a ha b hb hab => Prod.ext hab ?_
    exact ((mem_perm.mp (hτ ha)).symm.trans (congrArg τ hab)).trans (mem_perm.mp (hτ hb))
  have hs : T.card ≤ n := by simpa [he] using card_le_univ U
  refine ⟨?_,hs⟩
  have hh : (permsOfFinset Uᶜ).card = (n-T.card).factorial := by
    rw [card_perms_of_finset,card_compl,Fintype.card_fin,he]
  rw [← hh]
  refine card_le_card_of_injOn (fun σ => σ.trans τ.symm) ?_ ?_
  · intro σ hσ
    refine mem_perms_of_finset_iff.mpr fun {i} hi => mem_compl.mpr ?_
    intro hu
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    apply hi
    rw [Equiv.trans_apply,mem_perm.mp ((mem_filter.mp hσ).2 ha),
      ← mem_perm.mp (hτ ha),τ.symm_apply_apply]
  · intro σ _ ρ _ h
    exact Equiv.ext fun i => τ.symm.injective (congrArg (fun f : Perm (Fin n) => f i) h)

theorem perm_spread (hn : 0 < n) (T : Finset (Fin n × Fin n)) :
    mass (Law.uniform (Perm (Fin n))).wt (fun σ => T ⊆ permEdges σ) ≤
      (((n:ℝ)/Real.exp 1)^T.card)⁻¹ := by
  rw [uniform_mass,Fintype.card_perm,Fintype.card_fin]
  by_cases h : ∃ σ, T ⊆ permEdges σ
  · obtain ⟨τ,hτ⟩ := h
    obtain ⟨hh,hj⟩ := count_extensions _ _ hτ
    have hp : (0:ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    rw [div_le_iff₀ hp,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hh :
      ((univ.filter fun σ : Perm (Fin n) => T ⊆ permEdges σ).card:ℝ) ≤
      (↑(n-T.card).factorial : ℝ)) (by positivity)).trans (factorial_bound _ _ hj)
  · push_neg at h
    simp [h]
    positivity

end Matching
end Comparison
