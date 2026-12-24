import Arrays
import Mathlib.Data.Nat.Log
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {A : Type} [Fintype A]

def noSmaller (u : A → ℂ) (a : A) :=
  univ.filter (fun b => ‖u a‖ ≤ ‖u b‖)

abbrev GroupIndex (A : Type) [Fintype A] := Fin (Nat.log 2 (Fintype.card A) + 1)

def groupIndex (u : A → ℂ) (a : A) : GroupIndex A :=
  ⟨Nat.log 2 (noSmaller u a).card,
    Nat.lt_succ_of_le (Nat.log_mono_right (card_le_univ _))⟩

def rankBlock (u : A → ℂ) (k : GroupIndex A) :=
  univ.filter (fun a => groupIndex u a = k)

/-- All entries are covered, including zero and ties. No minimum
nonzero magnitude or dropped tail is needed. -/
theorem rank_cap (u : A → ℂ) (k : GroupIndex A) (a : A) (ha : a ∈ rankBlock u k) :
    ‖u a‖^2 * (rankBlock u k).card ≤ 2 * mass u := by
  obtain ⟨b,hb,minimal⟩ := exists_min_image (rankBlock u k) (fun i => ‖u i‖) ⟨a,ha⟩
  have E : (rankBlock u k).card ≤ (noSmaller u b).card :=
    card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _,minimal i hi⟩
  have eq : Nat.log 2 (noSmaller u b).card = Nat.log 2 (noSmaller u a).card :=
    congrArg Fin.val ((mem_filter.mp hb).2.trans (mem_filter.mp ha).2.symm)
  have hc : (noSmaller u a).card ≠ 0 :=
    (card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,le_refl ‖u a‖⟩⟩).ne'
  have H := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (noSmaller u b).card
  rw [eq,pow_succ] at H
  have B := E.trans (H.le.trans (Nat.mul_le_mul_right _ (Nat.pow_log_le_self _ hc)))
  have F : ‖u a‖^2 * (noSmaller u a).card ≤ mass u := by
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    apply (sum_le_sum (g := fun i => ‖u i‖^2) (fun i hi =>
      pow_le_pow_left₀ (norm_nonneg _) (mem_filter.mp hi).2 2)).trans
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have bb : ((rankBlock u k).card : ℝ) ≤ (noSmaller u a).card * (2:ℝ) := by
    exact_mod_cast B
  exact (mul_le_mul_of_nonneg_left bb (sq_nonneg _)).trans (by linarith)

end Candidate
