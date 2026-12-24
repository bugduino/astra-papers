import Align
noncomputable section
namespace Candidate
open Finset Mask
open scoped Classical ComplexConjugate
variable {R A : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A] [Nonempty A]
  {I : Finset R} {r t d s K B : ℕ} {v : ℝ}

theorem levelCost_mono {b j q : ℕ} (h : b ≤ B) :
    levelCost j t b d q v ≤ levelCost j t B d q v := by
  unfold levelCost
  gcongr

theorem levelCost_nn {j q : ℕ} (hv : 0 ≤ v) : 0 ≤ levelCost j t B d q v := by
  unfold levelCost; positivity

namespace HalfCode
variable (M : HalfCode R A r)
theorem joined_level (ht : 1 ≤ t) (hi : I.card+t=r) (hj : 0 < I.card)
    (S : R → Finset A) (non : ∀ i ∈ I, (S i).Nonempty)
    (u : R → A → ℂ) (unit : ∀ i ∈ I, mass (u i)=1)
    (support : ∀ i ∈ I, ∀ b, b ∉ S i → u i b = 0)
    (flat : ∀ i ∈ I, ∀ b, ‖u i b‖^2 * (S i).card ≤ 4)
    (hd : 0 < d) (hv : 0 ≤ v)
    (h : MixedMovingBound A t (3^I.card*s) K B v)
    (x : ArrayOn ↥Iᶜ A) (hx : x ∈ Joined s K (Partitions B)) :
    (∑ i : ↥M.words, block u I i.val * ‖x (M.read Iᶜ i)‖)^2 ≤
      levelCost I.card t B d (Fintype.card A) v * (Fintype.card A : ℝ)^t * mass x := by
  obtain ⟨F⟩ := layout_exists M.size hi (I := I) rfl ht
  have E : Fintype.card ↥F.L = 2*t := by
    have H := F.valid.size; rw [Fintype.card_coe]; omega
  obtain ⟨b,hb,sets,g,ha,hg,cap⟩ := F.branch_cap ht E hj h hx
  obtain ⟨p,V,_,kill,H⟩ := M.level539 ht hi hj S non b sets ha g hg
  let q : ℝ := Fintype.card A
  have qp : 0 < q := by unfold q; positivity
  obtain ⟨z,hz,eq⟩ := F.target_align M x (fun i => (Real.sqrt (q^t))⁻¹ * block u I i.val)
    (fun i => mul_nonneg (by positivity) (prod_nonneg fun _ _ => norm_nonneg _))
  have L := H u unit support flat z hz F.valid (F.asInput x) hd hv (cap p V kill)
  rw [eq,F.input_mass] at L
  have T := L.trans (mul_le_mul_of_nonneg_right (levelCost_mono hb) (mass_nn _))
  simp only [mul_assoc,← mul_sum] at T
  rw [mul_pow,inv_pow,Real.sq_sqrt (by positivity),inv_mul_le_iff₀ (pow_pos qp _)] at T
  apply T.trans
  exact le_of_eq (by unfold q; ring)
end HalfCode
end Candidate
