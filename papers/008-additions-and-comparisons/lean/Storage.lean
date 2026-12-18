import Feasible
import Wire
namespace Astra.Scales
noncomputable section
variable {L T : ℕ}

theorem fields_fit (hl : 0 < L) (ht : 0 < T) (hh : 2^51 ≤ L) (hT : T = 2^L) :
    (param L T hl ht).Fits L := by
  have hg : 2^256 * L^16 ≤ T := hT ▸ polynomial_gap (by omega)
  have ht2 : 2 ≤ T := by
    have := small hl hg (b:=2) (i:=0) (by norm_num) (by decide)
    simpa using this
  have ht5 : 2^136 * L^10 * T^4 ≤ T^5 := by
    rw [pow_succ' T 4]
    exact Nat.mul_le_mul_right _ (small hl hg (by norm_num) (by decide))
  constructor <;> dsimp only [param]
  · positivity
  · rw [Nat.mul_comm 6 L,pow_mul,← hT]
    refine le_trans (b:=T^4) ?_ (Nat.pow_le_pow_right ht (by decide))
    rw [pow_succ' T 3]
    exact Nat.mul_le_mul_right _ (small hl hg (by norm_num) (by decide))
  · positivity
  · rw [Nat.mul_comm 3 L,pow_mul,← hT,pow_succ' T 2]
    exact Nat.mul_le_mul_right _ (small hl hg (by norm_num) (by decide))
  · positivity
  · rw [Nat.mul_comm 512 L,pow_mul,← hT]
    refine (Nat.mul_le_mul ht2 (Nat.pow_le_pow_left ht5 100)).trans ?_
    rw [← pow_mul,← pow_succ']
    exact Nat.pow_le_pow_right ht (by decide)

theorem storage (hl : 0 < L) (ht : 0 < T) :
    (param L T hl ht).length L ≤ 64 * side L T ^ 3 := by
  have h1 : L^7*T^3 ≤ L^12*T^6 := by gcongr <;> omega
  have h2 : L^11*T^4 ≤ L^12*T^6 := by gcongr <;> omega
  dsimp only [Layout.length,Layout.headerLength,Layout.valueLength,param,side]
  nlinarith only [h1,h2,show 0 ≤ L^12*T^6 by positivity]

def cutoff (L : ℕ) := 128 * side L (2^L) ^ 3

lemma cutoff_lower (hl : 0 < L) : 2^L ≤ cutoff L := by
  have hs : 2^L ≤ side L (2^L) := by
    have hh : 0 < 2^68*L^4 := by positivity
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (show L ≤ L*2 by omega)).trans
      (by rw [pow_mul]; exact Nat.le_mul_of_pos_left _ hh)
  have hh : 0 < side L (2^L) := by unfold side; positivity
  exact hs.trans ((Nat.le_self_pow (by decide : 3 ≠ 0) _).trans
    (Nat.le_mul_of_pos_left _ (by decide)))

lemma cutoff_step (hl : 0 < L) : cutoff (L+1) ≤ 2^18 * cutoff L := by
  unfold cutoff side
  rw [pow_succ 2 L]
  have h : L+1 ≤ 2*L := by omega
  calc
    _ ≤ 128 * (2^68 * (2*L)^4 * (2^L*2)^2)^3 := by gcongr
    _ = _ := by ring

#print axioms storage
#print axioms fields_fit
end
end Astra.Scales
