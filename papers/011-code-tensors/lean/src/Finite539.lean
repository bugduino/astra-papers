import OverlapWords
import JoinedBlocks
import JoinedZero
import Limits
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {R A : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A] [Nonempty A]
  {I : Finset R} {r t d s K B : ℕ} {v ε : ℝ}

namespace HalfCode
variable (M : HalfCode R A r)
theorem finite539 (ht : 1 ≤ t) (hi : I.card+t=r)
    (hd : 0 < d) (hv : 0 ≤ v)
    (h : MixedMovingBound A t (3^I.card*s) K B v)
    (loss : mixedLoss I.card t B d (Fintype.card A) v ≤ ε)
    (uncontracted : v ≤ ε * (Fintype.card A : ℝ)^t) :
    ProjectedComparison M I s K B ε := by
  apply (M.exact_mixed_statement (I := I) (by omega) s K B ε).mp
  intro u unit w x hw mw mx hx
  let a := Real.sqrt ((Fintype.card A : ℝ)^t)
  have ha : 0 < a := by unfold a; positivity
  have E (y : ArrayOn ↥Iᶜ A) (hy : y ∈ Joined s K (Partitions B)) :
      overlap w y ^ 2 ≤ ε * mass w * mass y := by
    let V := spread u
    have H (i) (hi : i ∈ I) : mass (V i) = 1 := by rw [show V i = _ from dif_pos hi]; exact unit _
    obtain ⟨F⟩ := layout_exists M.size hi (I := I) rfl ht
    have G := M.overlap_words F u y
    simp only [HalfCode.read,F.split_read] at G
    have Z : overlap w y = overlap (M.contract I (pure u)) y / a := by
      unfold overlap
      rw [sum_div]
      apply sum_congr rfl
      intro i _
      rw [hw,show r-I.card = t by omega,div_mul_eq_mul_div]
    rw [Z,div_pow,div_le_iff₀ (pow_pos ha _),show a^2 = _ from Real.sq_sqrt (by positivity),
      mw,mul_one,mul_right_comm ε]
    apply (pow_le_pow_left₀ (overlap_nn _ _) G 2).trans
    rcases Nat.eq_zero_or_pos I.card with hj|hj
    · exact (M.empty_joined hi hj V h y hy).trans
        (mul_le_mul_of_nonneg_right uncontracted (mass_nn _))
    · exact (M.joined_blocks ht hi hj V H hd hv h y hy).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right loss (by positivity)) (mass_nn _))
  simpa only [mw,mx,mul_one] using overlap_closure w _ ε E x hx
end HalfCode
end Candidate
