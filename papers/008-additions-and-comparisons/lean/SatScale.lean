import SatBound
import Scale
import Mathlib.Data.Nat.Choose.Central
namespace Astra.Cert
noncomputable section
open Classical Scales
variable {L T r C : ℕ}

def halfDim (L : ℕ) := L + (40 + 4*CNF.width L)
def satBits (C L : ℕ) := (C+4096)*L

lemma half_le (hl : 40 ≤ L) : halfDim L ≤ 6*L := by
  have hh := Nat.log_lt_self 2 (show L ≠ 0 by omega)
  simp only [halfDim,CNF.width,if_neg (show L ≠ 0 by omega)]
  omega

lemma many_slots (hl : 40 ≤ L) (hT : T = 2^L) :
    2^80 * L^8 * T^2 ≤ 4^halfDim L := by
  have he := Nat.pow_le_pow_left (CNF.width_ok L).le 8
  calc
    _ ≤ 2^80 * (2^CNF.width L)^8 * T^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ he)
    _ = _ := by
      conv_rhs => rw [show (4:ℕ) = 2^2 by decide,← pow_mul]
      rw [hT,← pow_mul,← pow_mul,← pow_add,← pow_add]
      congr 1
      unfold halfDim
      ring

lemma slots_upper (hl : 0 < L) :
    5^(2*halfDim L) ≤ (2^220 * L^20) * 25^L := by
  have hw : 2^CNF.width L ≤ 2*L := by
    rw [CNF.width,if_neg hl.ne',pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hl.ne')
  rw [pow_mul,show (5:ℕ)^2 = 25 by decide,halfDim,pow_add,mul_comm]
  apply Nat.mul_le_mul_right
  calc
    _ ≤ (2^5)^(40+4*CNF.width L) := Nat.pow_le_pow_left (by decide) _
    _ = 2^200 * (2^CNF.width L)^20 := by
      rw [← pow_mul,← pow_mul,← pow_add]
      congr 1
      ring
    _ ≤ 2^200 * (2*L)^20 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw _)
    _ = _ := by ring

lemma room_radix (hr : 4096 ≤ r) (hL : L = 100*r) (hT : T = 2^L) :
    2^139*L^10*T^4 ≤ 256^(51*r) := by
  have he : 2^139*L^10 ≤ 2^r := by
    rw [hL,mul_pow,← mul_assoc]
    refine le_trans ?_ (polynomial_gap hr)
    exact Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right (by omega) (by decide))
  calc
    _ ≤ 2^r * (2^L)^4 := Nat.mul_le_mul he (le_of_eq (by rw [hT]))
    _ ≤ _ := by
      conv_rhs => rw [show (256:ℕ) = 2^8 by decide,← pow_mul]
      rw [← pow_mul,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

lemma radix_steps (hL : L = 100*r) : 512^(51*r) ≤ 25^L := by
  rw [hL,pow_mul,pow_mul]
  exact Nat.pow_le_pow_left (by norm_num) _

lemma has_constant : ∃ C : ℕ, multiplier 256 ≤ (2:ℤ)^C := by
  have h (z : ℤ) : z ≤ (2:ℤ)^z.natAbs := by
    have hh : z.natAbs < 2^z.natAbs := Nat.lt_two_pow_self
    have ht : (z.natAbs : ℤ) ≤ 2^z.natAbs := by exact_mod_cast hh.le
    omega
  exact ⟨_,h (multiplier 256)⟩

theorem sat_parameters (hl : 0 < L) (ht : 0 < T) (hr : 4096 ≤ r)
    (hL : L = 100*r) (hT : T = 2^L) (hc : multiplier 256 ≤ (2:ℤ)^C) :
    ReadySAT (param L T hl ht) (51*r) (satBits C L) (halfDim L) := by
  have hh : 40 ≤ L := by omega
  have he := many_slots hh hT
  have hh' := half_le hh
  have hb := room_radix hr hL hT
  constructor <;> dsimp only [param]
  · have hp : 0 < halfDim L := by unfold halfDim; omega
    apply le_of_mul_le_mul_left _ (show 0 < 2*halfDim L by omega)
    rw [← Nat.centralBinom_eq_two_mul_choose]
    refine le_trans ?_ (Nat.four_pow_le_two_mul_self_mul_centralBinom _ hp)
    refine le_trans (Nat.mul_le_mul_right _ (show 2*halfDim L ≤ 2*(6*L) by omega)) ?_
    refine le_trans ?_ he
    rw [show 2*(6*L)*(2^72*L^3*T^2) = (12*2^72)*L^4*T^2 by ring]
    gcongr <;> norm_num <;> omega
  · refine le_trans ?_ he
    rw [show 2*(2^38*L^3*T^2) = 2^39*L^3*T^2 by ring]
    gcongr <;> norm_num <;> omega
  · refine le_trans ?_ he
    rw [show 2^6*L*T^2 = 2^6*L^1*T^2 by ring]
    gcongr <;> norm_num <;> omega
  · gcongr <;> norm_num <;> omega
  · refine le_trans ?_ hb
    gcongr <;> norm_num
  · exact (le_of_eq (by ring)).trans hb
  · unfold satBits
    nlinarith
  · calc
      _ ≤ ((2:ℤ)^C)^(51*r) * 2^(4096*L) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (multiplier_pos _).le hc _) (by positivity)
      _ ≤ _ := by
        rw [← pow_mul,← pow_add]
        apply pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2)
        unfold satBits
        nlinarith

#print axioms sat_parameters
end
end Astra.Cert
