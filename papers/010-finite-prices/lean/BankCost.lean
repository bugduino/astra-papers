import BankSetup
import AsymCost
namespace Astra.Finite.Bank
noncomputable section
open Classical Finset CNF Cert
variable {i C : ℕ}

lemma four (hi : 2^100 ≤ i) : 4^(2*j i) ≤ 2^220*i^20*v i^2 := by
  have hw : 2^CNF.width i ≤ 2*i := by
    have hh : 0 < i := by omega
    rw [CNF.width,if_neg hh.ne',pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hh.ne')
  rw [j,add_assoc,mul_add,pow_add,mul_comm 2 (504*i),pow_mul,← v,mul_comm (v i^2)]
  apply Nat.mul_le_mul_right
  calc
    _ = 2^160*(2^CNF.width i)^16 := by
      rw [show (4:ℕ) = 2^2 by decide, ← pow_mul, ← pow_mul, ← pow_add]
      congr 1; ring
    _ ≤ 2^160*(2*i)^16 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw _)
    _ = 2^176*i^16 := by ring
    _ ≤ _ := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by omega) (by decide))

set_option maxHeartbeats 600000 in
lemma core {H N V m q l k t b a d D w : ℕ} (hh : 1024 ≤ H) (hn : 0 < N) (hv : N ≤ V)
    (hm : m ≤ H*N^2*V) (hq : q ≤ H*N^2*V) (hl : l ≤ H*V) (ht : t ≤ H*N^2)
    (hb : b ≤ H*N) (hk : k ≤ H*N) (ha : a ≤ H*N)
    (hw : w ≤ H) (hd : tensorCost d 4 w ≤ H^8*V^2)
    (hj : tensorCost D 512 w ≤ H^8*(N*V)) (hg : groupCost ≤ H) :
    1 + m + bankClauses q l k t b a d D w ≤ 4096 * H^9 * (N*V^2) := by
  have hp := work_est hh hw
  have pp : 0 < V := hn.trans_le hv
  have ht1 : N^2*V ≤ N*V^2 := by nlinarith [Nat.mul_le_mul_left (N*V) hv]
  have h0 (e : ℕ) (he : e ≤ 9) : H^e*N^2*V ≤ H^9*(N*V^2) := by
    rw [mul_assoc]; exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) he) ht1
  have h1 : H^2*N ≤ H^9*(N*V^2) := by
    refine le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (show 2 ≤ 9 by decide))
      (Nat.le_mul_of_pos_right _ (show 0 < V^2 by positivity))) le_rfl
  have h2 : H^2*V ≤ H^9*(N*V^2) := by
    apply Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by decide))
    exact (Nat.le_self_pow (by decide) _).trans (Nat.le_mul_of_pos_left _ hn)
  have hh0 : 0 < H := by omega
  have h3 : 0 < H^9*(N*V^2) := by positivity
  unfold bankClauses Ternary.batchCost foldCost
  calc
    _ ≤ 1 + H*N^2*V + (H*N^2*V*H +
      (H*V*(H*N^2*(H+H^3)+(H+H^8*(N*V))+H*N*(2*(H*N))*H^3) +
       H*N*(H+H^8*V^2)) + (H*N^2*V*15+H*N*(H*V*(H*N))*H)) := by gcongr
    _ ≤ _ := by
      have c₁ := h0 1 (by decide)
      have c₂ := h0 2 (by decide)
      have c₃ := h0 3 (by decide)
      have c₄ := h0 4 (by decide)
      have c₅ := h0 5 (by decide)
      have c₆ := h0 6 (by decide)
      ring_nf at h1 h2 h3 c₁ c₂ c₃ c₄ c₅ c₆ ⊢
      omega

end
end Astra.Finite.Bank
