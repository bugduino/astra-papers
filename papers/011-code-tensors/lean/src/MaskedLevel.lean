import MaskedCode
noncomputable section
namespace Candidate
open Finset Mask
open scoped Classical ComplexConjugate
variable {R A : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A] [Nonempty A]
  {I L : Finset R} {n r t d : ℕ} {J : Fin n ↪ R}

namespace HalfCode
variable (M : HalfCode R A r)

theorem masked_level (s : Remaining I L J r) (hr : n+t=r) (hn : I.card=n)
    (S : R → Finset A) (p : Law)
    (one : ∏ i ∈ I, p.θ * (S i).card = 1)
    (u : R → A → ℂ) (unit : ∀ i ∈ I, mass (u i)=1)
    (support : ∀ i ∈ I, ∀ b, b ∉ S i → u i b = 0)
    (flat : ∀ i ∈ I, ∀ b, ‖u i b‖^2 * (S i).card ≤ 4)
    (z : ↥M.words → ℂ)
    (hz : ∀ w, ‖z w‖ = (Real.sqrt ((Fintype.card A : ℝ)^t))⁻¹ * block u I w.val)
    (hd : 0 < d) {v : ℝ} (hv : 0 ≤ v) (y : sample A n × (↥L → A) → ℂ)
    (cap : ∀ ω, PartialCap t (fun i => y (ω,i)) (v * mass (fun i => y (ω,i)))) :
    ‖cross (branch p (plain p) (M.target (Equiv.refl (↥L → A)) z J)) y‖^2 ≤
      2 * (((d:ℝ)+1)^2 * (4^n / (Fintype.card A : ℝ)^t) * v +
        (2:ℝ)^L.card * 2^n / d) * mass y := by
  let V := M.subsetWords I S
  let b := fun i : ↥M.words => i.val ∘ J
  have E : Fintype.card ↥L = 2*t := by
    have := s.size; rw [Fintype.card_coe]; omega
  have supp (i : ↥M.words) (h : i ∉ V) : z i = 0 := by
    have he : ¬ kept I S i.val := fun a => h (mem_filter.mpr ⟨mem_univ _,a⟩)
    unfold kept at he
    push_neg at he
    obtain ⟨j,hj,hv⟩ := he
    have B : block u I i.val = 0 := prod_eq_zero hj (by simp [support j hj _ hv])
    exact norm_eq_zero.mp (by rw [hz,B,mul_zero])
  have small (ω : sample A n) (i : ↥M.words) (_ : i ∈ V) (h : live ω (b i)) :
      ‖kernel p ω (b i) * z i‖^2 ≤ 4^n / (Fintype.card A : ℝ)^t := by
    have H := spare u (fun j => (S j).card) I p.pos.le
      (fun _ _ => Nat.cast_nonneg _) one.ge flat i.val
    rw [hn] at H
    rw [norm_mul,mul_pow,kernel_sq,if_pos h,one_mul,hz,mul_pow,inv_pow,
      inv_pow,Real.sq_sqrt (by positivity)]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H (by positivity))
      (inv_nonneg.mpr (pow_nonneg p.pos.le _))).trans
    have hp := p.pos
    exact le_of_eq (by field_simp)
  have Z := M.weight_mass z (by omega : I.card+t=r) u unit hz
  have T := masked_bound p E (M.read L) b z (M.rivals I L S t) V hd supp
    (M.output_unique s (by omega)) (fun _ _ h e => mem_filter.mpr
      ⟨mem_univ _,(mem_filter.mp h).2,e⟩)
    (fun i => M.rival_cost s hr hn i S p.pos.le one.le) (by positivity) small y hv cap
  rw [Z,mul_one] at T
  rw [M.target_whole]
  exact T
end HalfCode
end Candidate
