import SatScale
namespace Astra.Cert
noncomputable section
open Classical Scales
variable {L T r C H Q w j d : ℕ}

lemma work_est (h : 1024 ≤ H) (hw : w ≤ H) : work w ≤ H^3 := by
  unfold work
  calc
    _ ≤ H + H*(2*(1+40*H)) + (1+40*H) := by gcongr
    _ ≤ H^3 := by nlinarith [Nat.mul_le_mul_right (H^2) h]

lemma transform_est (hh : 1024 ≤ H) (hw : w ≤ H)
    (hj : j ≤ 512) (hd : d ≤ H) (hp : j^d ≤ H*Q) :
    tensorCost d j w ≤ H^8 * Q := by
  have he : stepCost j w ≤ H^5 := by
    have h1 : H ≤ H^3 := Nat.le_self_pow (by decide) _
    unfold stepCost
    calc
      _ ≤ H^3+H*H^3 := Nat.add_le_add (hw.trans h1) (Nat.mul_le_mul (by omega) (work_est hh hw))
      _ = (1+H)*H^3 := by ring
      _ ≤ H^2*H^3 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = _ := by ring
  exact (Nat.mul_le_mul (Nat.mul_le_mul (show 2*d+1 ≤ H^2 by nlinarith) hp) he).trans
    (le_of_eq (by ring))

set_option maxHeartbeats 600000 in
lemma formula_cost (s : Layout) (hh : 1024 ≤ H) (ht : 0 < T) (hq : T^4 ≤ Q)
    (hr : s.r ≤ H*T^3) (hu : s.q ≤ H*T^3) (hl : s.l ≤ H*T^2) (hm : s.t ≤ H*T^4)
    (hb : s.b ≤ H*T^2) (hk : s.k ≤ H*T^2) (ha : s.a ≤ H*T^2)
    (hw : w ≤ H) (hd : tensorCost d 5 w ≤ H^8*Q)
    (hj : tensorCost j 512 w ≤ H^8*Q) :
    1 + s.r*s.r + size s d j w ≤ 4096 * H^9 * T^2 * Q := by
  have hp := work_est hh hw
  have h1 : H^3*T^6 ≤ H^9*T^2*Q := by
    rw [show H^3*T^6 = H^3*T^2*T^4 by ring]
    gcongr <;> omega
  have h2 : H^5*T^6 ≤ H^9*T^2*Q := by
    rw [show H^5*T^6 = H^5*T^2*T^4 by ring]
    gcongr <;> omega
  have h3 : H^2*T^6 ≤ H^9*T^2*Q := by
    rw [show H^2*T^6 = H^2*T^2*T^4 by ring]
    gcongr <;> omega
  have h4 : H^2*T^2 ≤ H^9*T^2*Q := by
    have : 0 < Q := (pow_pos ht _).trans_le hq
    exact (show H^2*T^2 ≤ H^9*T^2 by gcongr <;> omega).trans
      (Nat.le_mul_of_pos_right _ this)
  have h5 : H^6*T^6 ≤ H^9*T^2*Q := by
    rw [show H^6*T^6 = H^6*T^2*T^4 by ring]
    gcongr <;> omega
  have h6 : H^4*T^6 ≤ H^9*T^2*Q := by
    rw [show H^4*T^6 = H^4*T^2*T^4 by ring]
    gcongr <;> omega
  have h0 : 0 < H^9*T^2*Q := by have : 0 < Q := (pow_pos ht _).trans_le hq; positivity
  rw [size_eq]
  calc
    _ ≤ 1 + H*T^3*(H*T^3) + ((H*T^3+H*T^3)*(4*(H*T^3))*(H+(H+256*H^3)) +
      (H*T^2*(H*T^4*(H+H^3)+(H+H^8*Q)+H*T^2*(2*(H*T^2))*H^3) +
      H*T^2*(H+H^8*Q)) + ((H*T^3+H*T^3)*(4*(H*T^3))+H*T^2*(H*T^2*(H*T^2)))*H) := by gcongr
    _ ≤ 4096 * H^9 * T^2 * Q := by nlinarith only [h1,h2,h3,h4,h5,h6,h0]

def ceilingFactor (C : ℕ) := 2^220 + C + 4096

lemma envelope {b i : ℕ} (hl : 40 ≤ L) (hb : b ≤ ceilingFactor C) (hi : i ≤ 20) :
    b*L^i ≤ ceilingFactor C*L^20 :=
  Nat.mul_le_mul hb (Nat.pow_le_pow_right (by omega) hi)

theorem clauses_est (hl : 0 < L) (ht : 0 < T) (hh : 40 ≤ L) (hL : L = 100*r)
    (hT : T = 2^L) (C : ℕ) :
    1 + (param L T hl ht).r*(param L T hl ht).r +
      size (param L T hl ht) (2*halfDim L) (51*r) (satBits C L) ≤
      (4096 * ceilingFactor C^9)*L^180 * 100^L := by
  let H := ceilingFactor C * L^20
  have hu : 2^220 ≤ ceilingFactor C := by unfold ceilingFactor; omega
  have hx : 1024 ≤ H := by simpa [H] using envelope hh (i:=0) (show 1024 ≤ ceilingFactor C by omega) (by decide)
  have hw : satBits C L ≤ H := by
    simpa [satBits,H] using envelope hh (i:=1) (show C+4096 ≤ ceilingFactor C by
      unfold ceilingFactor; omega) (by decide)
  have h1 : 12*L ≤ H := by simpa [H] using envelope hh (i:=1) (show 12 ≤ ceilingFactor C by omega) (by decide)
  have hd : tensorCost (2*halfDim L) 5 (satBits C L) ≤ H^8*(25^L) := by
    apply transform_est hx hw (by decide) (by have := half_le hh; omega)
    exact (slots_upper hl).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hu))
  have hj : tensorCost (51*r) 512 (satBits C L) ≤ H^8*(25^L) :=
    transform_est hx hw le_rfl (by omega) ((radix_steps hL).trans (Nat.le_mul_of_pos_left _ (by omega)))
  have ht4 : T^4 ≤ 25^L := by
    rw [hT,pow_right_comm]
    exact Nat.pow_le_pow_left (by decide) _
  have he : 4096*H^9*T^2*25^L = (4096 * ceilingFactor C^9)*L^180 * 100^L := by
    rw [hT,pow_right_comm 2 L,show (100:ℕ) = 2^2*25 by decide,mul_pow (2^2) 25]
    unfold H
    ring
  rw [← he]
  apply formula_cost _ hx ht ht4 _ _ _ _ _ _ _ hw hd hj
  all_goals
    dsimp only [param]
    apply Nat.mul_le_mul_right
    first | apply envelope hh | rw [← pow_one L]; apply envelope hh
    · exact le_trans (by norm_num) hu
    · decide

#print axioms clauses_est
end
end Astra.Cert
