import JoinedLevel
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {R A : Type} [Fintype A] [DecidableEq A] {I : Finset R}

def flatOn (S : Finset A) (a : A) : ℂ :=
  if a ∈ S then ((Real.sqrt (S.card:ℝ))⁻¹ : ℝ) else 0

omit [Fintype A] in
theorem flat_norm (S : Finset A) (a : A) (ha : a ∈ S) :
    ‖flatOn S a‖^2 * S.card = 1 := by
  have H := card_pos.mpr (show S.Nonempty from ⟨_,ha⟩)
  rw [flatOn,if_pos ha,Complex.norm_real,Real.norm_eq_abs,sq_abs,inv_pow,
    Real.sq_sqrt (by positivity)]
  exact inv_mul_cancel₀ (by positivity)

theorem flat_unit (S : Finset A) (h : S.Nonempty) : mass (flatOn S) = 1 := by
  have E : mass (flatOn S) = ∑ _i ∈ S, (S.card:ℝ)⁻¹ := by
    unfold mass
    rw [← sum_subset (subset_univ S) (f := fun i => ‖flatOn S i‖^2)
      (fun i _ hi => by simp [flatOn,hi])]
    apply sum_congr rfl
    intro i hi
    rw [flatOn,if_pos hi,Complex.norm_real,Real.norm_eq_abs,sq_abs,inv_pow,
      Real.sq_sqrt (by positivity)]
  have := card_pos.mpr h
  rw [E,sum_const,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]

theorem rank_majorant (u : A → ℂ) (unit : mass u = 1)
    (k : GroupIndex A) (a : A) (ha : a ∈ rankBlock u k) :
    ‖u a‖ ≤ 2 * ‖flatOn (rankBlock u k) a‖ := by
  have H := rank_cap u k a ha
  have E := flat_norm _ _ ha
  have pos := card_pos.mpr (show (rankBlock u k).Nonempty from ⟨_,ha⟩)
  have B : ‖u a‖^2 ≤ (2 * ‖flatOn (rankBlock u k) a‖)^2 := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < (rankBlock u k).card by positivity)
    rw [mul_pow,mul_assoc,E]
    rw [unit] at H; linarith
  exact le_of_sq_le_sq B (by positivity)

namespace HalfCode
variable [DecidableEq R]
omit [Fintype A] [DecidableEq R] [DecidableEq A] in
theorem block_nn (u : R → A → ℂ) (I : Finset R) (x : R → A) : 0 ≤ block u I x :=
  prod_nonneg fun _ _ => norm_nonneg _

theorem block_majorant (u : R → A → ℂ) (unit : ∀ i ∈ I, mass (u i)=1)
    (k : I → GroupIndex A) (x : R → A) (hx : kept I (level u k) x) :
    block u I x ≤ 2^I.card * block (fun i => flatOn (level u k i)) I x := by
  rw [block,block,← prod_const,← prod_mul_distrib]
  apply prod_le_prod (fun _ _ => norm_nonneg _)
  intro i hi
  have h := hx i hi
  rw [level,dif_pos hi] at h ⊢
  exact rank_majorant _ (unit _ hi) _ _ h
end HalfCode
end Candidate
