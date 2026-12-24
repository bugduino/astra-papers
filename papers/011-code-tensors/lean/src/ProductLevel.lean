import ProductColors
import Spare
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {R A : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A] {I L : Finset R}
  {n r t : ℕ} {J : Fin n ↪ R}

namespace HalfCode
variable (M : HalfCode R A r)

theorem product_level (s : Remaining I L J r)
    (hr : n+t=r) (hn : I.card = n) (S : R → Finset A)
    (u : R → A → ℂ) (bound : ∀ i ∈ I, ∀ b ∈ S i, ‖u i b‖^2 * (S i).card ≤ 2)
    (x : (↥L → A) × (Fin n → A) → ℂ) {p : ℝ} (hp : 0 ≤ p) (cap : RowCap t x p) :
    (∑ i : ↥(M.subsetWords I S),
      block u I i.val.val * ‖x (M.read L i.val,i.val.val ∘ J)‖)^2 ≤
      4^n * selectCost L.card n * p * mass x := by
  let N (i : R) := max (1:ℝ) (S i).card
  have E : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ ∏ i ∈ I, θ * N i = 1 := by
    by_cases h : 0 < I.card
    · obtain ⟨d,_,hd⟩ := Mask.density_law I h N
        (q := max (1:ℝ) (Fintype.card A)) (fun _ _ => le_max_left _ _)
        (fun i _ => max_le_max le_rfl (by exact_mod_cast card_le_univ (S i)))
      exact ⟨d.θ,d.pos,d.bound,hd⟩
    · rw [card_eq_zero.mp (Nat.eq_zero_of_not_pos h)]
      exact ⟨1,one_pos,le_rfl,prod_empty⟩
  obtain ⟨θ,hθ,hb,eq⟩ := E
  obtain ⟨c,hc,lo,hi⟩ := color_choice hθ hb
  have one : ∏ i ∈ I, θ * (S i).card ≤ 1 := by
    exact (prod_le_prod (fun _ _ => by positivity) (fun _ _ =>
      mul_le_mul_of_nonneg_left (le_max_right _ _) hθ.le)).trans eq.le
  let V := M.subsetWords I S
  let w (i : ↥V) := ‖x (M.read L i.val,i.val.val ∘ J)‖
  let a := Real.sqrt (2^n * θ^n)
  have he (z : ↥V) : block u I z.val.val ≤ a := by
    apply Real.le_sqrt_of_sq_le
    rw [← hn]
    have K (i : R) (hi : i ∈ I) : ‖u i (z.val.val i)‖^2 * N i ≤ 2 := by
      have mem : z.val.val i ∈ S i := (mem_filter.mp z.property).2 i hi
      have pc : (1:ℝ) ≤ (S i).card := by exact_mod_cast card_pos.mpr ⟨_,mem⟩
      rw [show N i = _ from max_eq_right pc]
      exact bound i hi _ mem
    rw [← mul_one (block u I z.val.val ^ 2),← eq,block,← prod_pow,← prod_mul_distrib,
      ← mul_pow,← prod_const]
    apply prod_le_prod
    · intro i _
      have hn' : 0 ≤ N i := zero_le_one.trans (le_max_left _ _)
      positivity
    intro i hi
    rw [← mul_assoc,mul_right_comm]
    exact mul_le_mul_of_nonneg_right (K i hi) hθ.le
  have F : ∑ i : ↥V, block u I i.val.val * w i ≤ a * ∑ i, w i := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (he i) (norm_nonneg _)
  have nn (i : ↥V) (_ : i ∈ (univ : Finset ↥V)) : 0 ≤ block u I i.val.val * w i :=
    mul_nonneg (prod_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _)
  apply (pow_le_pow_left₀ (sum_nonneg nn) F 2).trans
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left (M.product_colors s hr hn S hθ one x cap c hc lo)
    (sq_nonneg _)).trans
  have fact : a^2 * (c:ℝ)^n ≤ 4^n := by
    unfold a
    rw [Real.sq_sqrt (by positivity),← mul_pow,← mul_pow,mul_assoc]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have mx := mass_nn x
  have pc : 0 ≤ selectCost L.card n := sq_nonneg _
  have G := mul_le_mul_of_nonneg_right fact
    (show 0 ≤ selectCost L.card n * p * mass x by positivity)
  exact le_trans (le_of_eq (by ring)) (G.trans (le_of_eq (by ring)))
end HalfCode
end Candidate
