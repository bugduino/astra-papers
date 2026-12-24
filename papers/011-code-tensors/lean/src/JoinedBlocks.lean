import Majorant
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {R A : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A] [Nonempty A]
  {I : Finset R} {r t d s K B : ℕ} {v : ℝ}

def mixedLoss (j t b d q : ℕ) (v : ℝ) :=
  (((Nat.log 2 q : ℝ)+1)^j)^2 * (4^j * levelCost j t b d q v)

namespace HalfCode
variable (M : HalfCode R A r)
theorem joined_blocks (ht : 1 ≤ t) (hi : I.card+t=r) (hj : 0 < I.card)
    (u : R → A → ℂ) (unit : ∀ i ∈ I, mass (u i)=1)
    (hd : 0 < d) (hv : 0 ≤ v)
    (h : MixedMovingBound A t (3^I.card*s) K B v)
    (x : ArrayOn ↥Iᶜ A) (hx : x ∈ Joined s K (Partitions B)) :
    (∑ i : ↥M.words, block u I i.val * ‖x (M.read Iᶜ i)‖)^2 ≤
      mixedLoss I.card t B d (Fintype.card A) v * (Fintype.card A : ℝ)^t * mass x := by
  let f (i : ↥M.words) := block u I i.val * ‖x (M.read Iᶜ i)‖
  let T := ↥I → GroupIndex A
  let tag (i : ↥M.words) := indexOf I u i.val
  let g (k : T) := ∑ i ∈ univ.filter (fun i => tag i = k), f i
  have E (k : T) : (g k)^2 ≤ 4^I.card *
      (levelCost I.card t B d (Fintype.card A) v * (Fintype.card A : ℝ)^t * mass x) := by
    let V := univ.filter (fun i => tag i = k)
    by_cases non : V.Nonempty
    · let S := level u k
      let z := fun i => flatOn (S i)
      have good (i : ↥M.words) (hi : i ∈ V) : kept I S i.val :=
        (level_iff u k i.val).mpr (mem_filter.mp hi).2
      have N (j) (hj : j ∈ I) : (S j).Nonempty := by
        obtain ⟨i,h⟩ := non
        exact ⟨_,good i h j hj⟩
      have Z (i) (_ : i ∈ I) (b) (h : b ∉ S i) : z i b = 0 := by simp [z,flatOn,h]
      have C (i) (_ : i ∈ I) (b) : ‖z i b‖^2 * (S i).card ≤ 4 := by
        by_cases e : b ∈ S i
        · rw [show ‖z i b‖^2 * _ = 1 from flat_norm _ _ e]; norm_num
        · simp [z,flatOn,e]
      have A1 := M.joined_level ht hi hj S N z (fun i h => flat_unit _ (N i h)) Z C hd hv h x hx
      have A2 : g k ≤ 2^I.card * ∑ i : ↥M.words, block z I i.val * ‖x (M.read Iᶜ i)‖ := by
        rw [mul_sum]
        apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ V)
          (fun i _ _ => mul_nonneg (by positivity) (mul_nonneg (block_nn _ _ _) (norm_nonneg _))))
        apply sum_le_sum
        intro i hi
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (block_majorant u unit k i.val (good i hi)) (norm_nonneg _)
      have gn : 0 ≤ g k := sum_nonneg fun _ _ => mul_nonneg (block_nn _ _ _) (norm_nonneg _)
      apply (pow_le_pow_left₀ gn A2 2).trans
      rw [mul_pow,← pow_mul,mul_comm I.card 2,pow_mul,show (2:ℝ)^2=4 by norm_num]
      exact mul_le_mul_of_nonneg_left A1 (by positivity)
    · have eq : g k = 0 := sum_eq_zero fun i h => (non ⟨i,h⟩).elim
      have pc := levelCost_nn (B := B) (t := t) (d := d) (q := Fintype.card A) (j := I.card) hv
      have := mass_nn x
      rw [eq,zero_pow (by decide : 2 ≠ 0)]
      positivity
  have L := sum_squared g
  rw [show (∑ k, g k) = ∑ i, f i from sum_fiberwise univ tag f] at L
  have G := sum_le_sum (s := univ) (fun k _ => E k)
  rw [sum_const,card_univ,nsmul_eq_mul] at G
  apply L.trans
  apply (mul_le_mul_of_nonneg_left G (Nat.cast_nonneg _)).trans
  have tc : Fintype.card T = (Nat.log 2 (Fintype.card A)+1)^I.card := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
  rw [tc,mixedLoss]
  push_cast
  exact le_of_eq (by ring)
end HalfCode
end Candidate
