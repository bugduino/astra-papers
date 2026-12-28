import DirectPartition
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Positivity

/-! Gate counts for the partition construction and the two-sided
estimates for the binomial coefficient used in Section 8. -/
namespace Comparison.Direct
open Finset Real
noncomputable section

variable {N k c s : ℕ}

theorem binomial_upper (N : ℕ) (hk : 0 < k) :
    (N.choose k : ℝ) ≤ (exp 1 * N / (k : ℝ)) ^ k := by
  have he := pow_div_factorial_le_exp (k : ℝ) (by positivity) k
  rw [← mul_one (k : ℝ),exp_nat_mul,mul_one] at he
  calc
    _ ≤ (N : ℝ)^k / k.factorial := Nat.choose_le_pow_div _ _
    _ = ((k : ℝ)^k / k.factorial) * ((N : ℝ)^k / (k : ℝ)^k) := by
      have h : (0 : ℝ) < k := by positivity
      field_simp; ring
    _ ≤ exp 1 ^ k * ((N : ℝ)^k / (k : ℝ)^k) :=
      mul_le_mul_of_nonneg_right he (by positivity)
    _ = _ := by rw [div_pow,mul_pow,← mul_div_assoc]

/-- Every length-k word over N letters is supported in some k-set. -/
theorem binomial_lower (hk : 0 < k) (hkn : k ≤ N) :
    ((N : ℝ) / k) ^ k ≤ N.choose k := by
  let W := (univ : Finset (Fin N)).powersetCard k
  let words := fun A : Finset (Fin N) =>
    (univ : Finset (Fin k → Fin N)).filter (fun f => ∀ j, f j ∈ A)
  have he : W.biUnion words = univ := by
    refine eq_univ_of_forall ?_
    intro f
    have h : (univ.image f).card ≤ k := by
      simpa using (card_image_le (s := univ) (f := f))
    obtain ⟨A,hs,hs',hc⟩ := exists_subsuperset_card_eq
      (subset_univ (univ.image f)) h (by simpa using hkn)
    exact mem_biUnion.mpr ⟨A,mem_powersetCard.mpr ⟨hs',hc⟩,
      mem_filter.mpr ⟨mem_univ _,fun j => hs (mem_image_of_mem f (mem_univ j))⟩⟩
  have hcnt (A) (ha : A ∈ W) : (words A).card ≤ k ^ k := by
    let enc : {f // f ∈ words A} → (Fin k → A) :=
      fun f j => ⟨f.val j,(mem_filter.mp f.2).2 j⟩
    have hi : Function.Injective enc := by
      intro f g h
      exact Subtype.ext (funext fun j => congrArg Subtype.val (congrFun h j))
    have h := Fintype.card_le_of_injective enc hi
    rw [Fintype.card_coe,Fintype.card_pi_const,Fintype.card_coe,
      (mem_powersetCard.mp ha).2] at h
    exact h
  have h := card_biUnion_le_card_mul W words _ hcnt
  rw [he,card_univ,Fintype.card_pi_const,Fintype.card_fin,
    show W.card = N.choose k by rw [card_powersetCard,card_univ,Fintype.card_fin]] at h
  rw [div_pow,div_le_iff₀ (by positivity)]
  exact_mod_cast h

theorem part_count (hc : 2 ≤ c) (hck : c < k) :
    let t := (k-1)/c
    0 < t ∧ t*c < k ∧ k ≤ 4*c*t ∧ t ≤ k := by
  intro t
  have hc' : 0 < c := by omega
  have ht : 0 < t := Nat.div_pos (by omega) hc'
  have hu : t*c ≤ k-1 := Nat.div_mul_le_self _ _
  have hv : k-1 < c*(t+1) := Nat.lt_mul_div_succ _ hc'
  have hct : c ≤ c*t := by exact Nat.le_mul_of_pos_right _ ht
  have h1 : k-1+1 = k := by omega
  exact ⟨ht,by omega,by nlinarith, (Nat.div_le_self _ _).trans (by omega)⟩

private theorem part_size {t : ℕ} (ht : 0 < t) (hk : k ≤ 4*c*t) (hk' : 0 < k)
    (hkn : k ≤ N) :
    ((N/t + 1 : ℕ) : ℝ) / ((c : ℝ)+1) ≤ 4 * (N : ℝ) / k := by
  have h : (k : ℝ) ≤ 4 * c * (t : ℝ) := by exact_mod_cast hk
  have hN : (k : ℝ) ≤ N := by exact_mod_cast hkn
  have hdiv : ((N/t : ℕ) : ℝ) * k ≤ 4 * c * (N : ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (Nat.cast_div_le (m := N) (n := t)) (by positivity)) ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg N)]
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem part_gate_cost (k : ℕ) : k ^ 2 + 1 ≤ 4 ^ k := by
  have h := Nat.pow_lt_pow_left (show k < 2 ^ k from Nat.lt_two_pow_self)
    (show (2 : ℕ) ≠ 0 by decide)
  rw [← pow_mul,mul_comm k,pow_mul] at h
  exact h

def upperConstant := 16 * exp 1

/-- A monotone Boolean circuit with at most k(C N/k)^(c+1) operation
gates, where C = 16e. It also decides exact k-clique when c+1 = k. -/
theorem partition_upper (V : Type) [Fintype V] [DecidableEq V]
    (hc : 2 ≤ c) (hck : c < k) (hkn : k ≤ Fintype.card V) :
    ∃ (s : ℕ) (C : Circuit (V × V) s), Boolean C ∧ Solves k c C ∧
      (k = c+1 → Exact k C) ∧
      (s : ℝ) ≤ (k : ℝ) * (upperConstant * Fintype.card V / k) ^ (c+1) := by
  let t := (k-1)/c
  obtain ⟨ht,hk,hkt,htk⟩ := part_count hc hck
  obtain ⟨s,C,hb,hsol,hex,hcnt⟩ := partition_circuit (V := V) ht hk
  refine ⟨s,C,hb,hsol,hex,?_⟩
  let n := Fintype.card V / t + 1
  have hbin : (n.choose (c+1) : ℝ) ≤ (exp 1 * (4 * Fintype.card V / k)) ^ (c+1) := by
    refine le_trans (binomial_upper _ (Nat.succ_pos _)) ?_
    apply pow_le_pow_left₀ (by positivity)
    rw [mul_div_assoc,Nat.cast_add c 1,Nat.cast_one]
    exact mul_le_mul_of_nonneg_left (part_size ht hkt (by omega) hkn) (exp_pos _).le
  calc
    _ ≤ (k : ℝ) * (n.choose (c+1) : ℝ) * 4 ^ (c+1) := by
      have hu := hcnt.trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ htk)
        (part_gate_cost (c+1)))
      exact_mod_cast hu
    _ ≤ (k : ℝ) * (exp 1 * (4 * Fintype.card V / k)) ^ (c+1) * 4 ^ (c+1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbin (by positivity))
        (by positivity)
    _ = _ := by
      rw [mul_assoc, ← mul_pow]
      congr 2
      unfold upperConstant
      ring

end
end Comparison.Direct
