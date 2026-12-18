import Scale
namespace Astra.Scales
noncomputable section
variable {L T : ℕ}

lemma sampler_rate (hl : 0 < L) (ht : 2 ≤ T) (hg : 2^256 * L^16 ≤ T) (hT : T = 2^L) :
    2*(2^204*L^10*T^6*T)*(3*(2^38*L^3*T^2)) ≤ h L T * 2^(8*L) := by
  have he : (3*2^37)*L^4 ≤ T := small hl hg (by norm_num) (by decide)
  rw [Nat.mul_comm 8 L,pow_mul,← hT]
  calc
    _ = h L T * ((3*2^37)*L^4 * T^3) := by unfold h; ring
    _ ≤ h L T * (T * T^3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ he)
    _ ≤ _ := Nat.mul_le_mul_left _ (by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by decide))

set_option maxHeartbeats 600000 in
theorem feasible (hl : 0 < L) (ht : 0 < T) (hh : 2^51 ≤ L) (hT : T = 2^L) :
    (param L T hl ht).Bounds (g L T) (ell L T) (u L T) (p L T) (e L T)
      (h L T) (c L T) T := by
  have hg : 2^256 * L^16 ≤ T := hT ▸ polynomial_gap (by omega)
  have ht2 : 2 ≤ T := by
    have := small hl hg (b:=2) (i:=0) (by norm_num) (by decide)
    simpa using this
  have hma : 2^204 * L^10 * T^6 ≤ T^7 := by
    rw [pow_succ' T 6]
    exact Nat.mul_le_mul_right _ (small hl hg (by norm_num) (by decide))
  have hk : 3*(2^38*L^3*T^2)*2 ≤ T^3 := by
    rw [show 3*(2^38*L^3*T^2)*2 = (6*2^38)*L^3*T^2 by ring,pow_succ' T 2]
    exact Nat.mul_le_mul_right _ (small hl hg (by norm_num) (by decide))
  have ht5 : 2^136 * L^10 * T^4 ≤ T^5 := by
    rw [pow_succ' T 4]
    exact Nat.mul_le_mul_right _ (small hl hg (by norm_num) (by decide))
  have hlarge : 4 ≤ L := by omega
  have hm : 0 < L^10*T^6 := by positivity
  have ha : 0 < L^10*T^4 := by positivity
  constructor <;> dsimp only [param,Layout.cost,g,ell,u,p,e,h,c]
  · positivity
  · positivity
  · exact ht
  · gcongr <;> norm_num <;> omega
  · exact le_of_eq (by ring)
  · generalize L^6 = l
    generalize T^3 = t
    rw [mul_assoc,mul_assoc,mul_assoc]
    omega
  · positivity
  · positivity
  · exact le_of_eq (by ring)
  · ring_nf
    gcongr <;> norm_num <;> omega
  · positivity
  · calc
      _ = 2^204 * (L^9 * 4) * T^6 := by ring
      _ ≤ 2^204 * (L^9 * L) * T^6 := by gcongr
      _ = _ := by ring
  · apply entropy hT ht2 hma hk
    · ring_nf
      gcongr <;> norm_num <;> omega
    · ring
    · rw [mul_assoc]
      omega
  · calc
      _ = 2^51 * (2^156*L^11*T^6) := by ring
      _ ≤ L * (2^156*L^11*T^6) := Nat.mul_le_mul_right _ hh
      _ = _ := by ring
  · exact sampler_rate hl ht2 hg hT
  · exact le_of_eq (by ring)
  · rw [mul_assoc]
    omega
  · positivity
  · gcongr <;> norm_num <;> omega
  · exact le_of_eq (by ring)
  · ring_nf
    gcongr <;> norm_num <;> omega
  · positivity
  · exact le_of_eq (by ring)
  · exact le_of_eq (by ring)
  · exact width hT ht2 ht5 (by omega)
  · have hh1 : 3*(2^38*L^3*T^2) ≤ 2^198*L^12*T^6 := by
      rw [show 3*(2^38*L^3*T^2) = (3*2^38)*L^3*T^2 by ring]
      gcongr <;> norm_num <;> omega
    nlinarith only [hh1,show 0 ≤ L^12*T^6 by positivity]
  · positivity
  · ring_nf
    gcongr <;> norm_num <;> omega

#print axioms feasible
end
end Astra.Scales
