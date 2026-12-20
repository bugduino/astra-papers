import PackedFit
namespace Astra.Finite.Packed
noncomputable section
set_option exponentiation.threshold 2048
set_option maxHeartbeats 650000
open Classical Finset Bank
variable {i : ℕ}

lemma budget (hi : 2^100 ≤ i) (ht : 17 ≤ U i) :
    2^rare i*Q i ≤ U i^(29*(2*K i*(F i*A i))) := by
  have hn := np i
  have hp : 0 < i := by omega
  have hq : Q i ≤ 2^rare i := by
    refine le_trans ?_ Nat.lt_two_pow_self.le
    have := (vp2 i).trans (Nat.pow_le_pow_right hn (show 2 ≤ 3 by decide))
    unfold Q rare; omega
  refine (Nat.mul_le_mul_left _ hq).trans ?_
  rw [←pow_add]
  refine le_trans ?_ (Nat.pow_le_pow_left (by omega : 2 ≤ U i) _)
  apply Nat.pow_le_pow_right (by decide)
  have := Nat.le_mul_of_pos_left (n i^3) (pow_pos hp 9)
  unfold K F A rare
  ring_nf at this ⊢
  omega

lemma scale (hi : 2^100 ≤ i) :
    Factory (M i) (Q i) (H i) (L i) (D i) (E i) (Z i) (J i) (Y i) (U i) (K i)
      (R i) (F i) (A i) (G i) (n i) (V i) (w i) (rare i) := by
  have hp : 0 < i := by omega
  have hn := np i
  have hv := vp i
  have hu : 17 ≤ U i := by
    have : 0 < i^9 * n i^2 := by positivity
    unfold U; rw [mul_assoc]; omega
  constructor
  · unfold K; positivity
  · unfold A; positivity
  · unfold R; omega
  · unfold D; omega
  · have hh : 2^167*i^4 ≤ T i := small hi (by decide) (by decide)
    have h1 := Nat.mul_le_mul hh ((nv i).trans (vt i))
    have h2 : T i ≤ 2^2^J i := Nat.pow_le_pow_right (by decide) (heights hi).1
    have h3 := Nat.mul_le_mul h2 h2
    rw [←mul_pow] at h3
    refine le_trans ?_ (h3.trans (Nat.pow_le_pow_left (by decide : 2*2 ≤ 16) _))
    unfold R K; ring_nf at h1 ⊢; omega
  · rw [count]
    have := enough hi
    have := sp hp
    have hh : H i = 64*(H i/64) := by
      unfold H Fixed.dist Fixed.units
      have he : (2:ℕ)^14986 = 64 * 2^14980 := by
        rw [show (14986:ℕ) = 6+14980 by decide,pow_add,show (2:ℕ)^6 = 64 by decide]
      rw [he,mul_left_comm, Nat.mul_div_cancel_left _ (by decide)]
    unfold Z; omega
  · exact (bases hi).1
  · exact entropy hi
  · rw [vpow]; exact le_rfl
  · exact (bases hi).2.1
  · exact (bases hi).2.2
  · have hh : M i*D i/U i ≤ v i := Nat.div_le_of_le_mul (by rw [mul_comm (U i)]; exact volume hi)
    rw [vpow]; unfold Q; omega
  · have := Nat.mod_add_div (Q i*U i) (M i)
    have := Nat.mod_lt (Q i*U i) (mp i)
    unfold E; rw [add_mul,one_mul,mul_comm _ (M i)]; omega
  · exact hu
  · have he := Nat.mul_le_mul (Nat.pow_le_pow_right hp (show 4 ≤ 9 by decide))
      (Nat.le_self_pow (by decide : 2 ≠ 0) (n i))
    unfold K U; rw [mul_assoc]; omega
  · unfold U F K; ring_nf; omega
  · have := Nat.mul_le_mul_right (n i^2) (Nat.mul_le_mul_right (i^5)
      (show 2^22 ≤ i^4 by exact le_trans (by omega) (Nat.le_self_pow (by decide) _)))
    unfold F A U; ring_nf at this ⊢; omega
  · exact Nat.mul_pos hn (rank hi).1
  · have := Nat.mul_le_mul_right (n i^2) (Nat.pow_le_pow_right hp (show 4 ≤ 5 by decide))
    unfold G R K F A; ring_nf at this ⊢; omega
  · unfold V F A K; ring_nf; omega
  · exact budget hi hu
  · exact wide hi
  · exact gap hi

#print axioms scale
end
end Astra.Finite.Packed
