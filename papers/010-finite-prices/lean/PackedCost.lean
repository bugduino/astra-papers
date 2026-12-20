import PackedSpace
import AsymCost
namespace Astra.Finite.Packed
noncomputable section
open Classical Finset CNF Cert Bank
set_option exponentiation.threshold 2048
set_option synthInstance.maxSize 4096
variable {i C : ℕ}

def total (C i : ℕ) := bankClauses (Fintype.card (Root i)) (Q i) (K i) (U i) (F i) (A i) (2*j i) (200*i) (W C i)
def fac (C : ℕ) := 2^700 + 200*C
def price (C : ℕ) := 4096*(fac C)^9
def load (C i : ℕ) := price C*i^180*(n i*v i^2)

set_option maxHeartbeats 650000 in
lemma cost (hi : 2^100 ≤ i) (C : ℕ) : 1 + M i + total C i ≤ load C i := by
  have hp : 0 < i := by omega
  let H := fac C*i^20
  have en {c z : ℕ} (hc : c ≤ fac C) (hz : z ≤ 20) : c*i^z ≤ H :=
    Nat.mul_le_mul hc (Nat.pow_le_pow_right hp hz)
  have en1 {c : ℕ} (hc : c ≤ fac C) : c*i ≤ H := by simpa using en hc (show 1 ≤ 20 by decide)
  have hf : 2^700 ≤ fac C := by unfold fac; omega
  have hh : 2^700 ≤ H := le_trans hf (Nat.le_mul_of_pos_right _ (by positivity))
  have hu : 1024 ≤ H := by omega
  have hw : W C i ≤ H := en1 (by unfold fac; omega)
  have hd : tensorCost (2*j i) 4 (W C i) ≤ H^8*v i^2 := by
    apply transform_est hu hw (by decide)
    · exact le_trans (by have := jle hi; omega : 2*j i ≤ 1024*i) (en1 (by omega))
    · exact (four hi).trans (Nat.mul_le_mul_right _ (en (by omega) (by decide)))
  have hj : tensorCost (200*i) 512 (W C i) ≤ H^8*(n i*v i) :=
    transform_est hu hw (by decide) (en1 (by omega))
      ((radix2 i).trans (Nat.le_mul_of_pos_left _ (by omega)))
  rw [show load C i = 4096 * H^9 * (n i*v i^2) by unfold load H price; ring]
  have hm : M i ≤ H*n i^2*v i := by
    refine le_trans (meter hi).2 ?_
    unfold s; rw [← mul_assoc,← mul_assoc]; gcongr; exact en (by omega) (by decide)
  unfold total
  refine core hu (np i) (nv i) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hw hd hj
    ((show groupCost ≤ 2^35 by decide).trans (by omega))
  · exact hm
  · have := groups i; omega
  · exact Nat.mul_le_mul_right _ (by omega)
  · exact Nat.mul_le_mul_right _ (en (by omega) (by decide))
  · exact Nat.mul_le_mul_right _ (en (by omega) (by decide))
  · unfold K; apply Nat.mul_le_mul_right; simpa using en (by omega : 1 ≤ fac C) (by decide : 4 ≤ 20)
  · exact Nat.mul_le_mul_right _ (by omega)
end
end Astra.Finite.Packed
