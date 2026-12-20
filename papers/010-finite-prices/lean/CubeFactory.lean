import CubeScales
import Factory
namespace Astra.Finite.Cubic
noncomputable section
set_option exponentiation.threshold 2048
set_option maxHeartbeats 650000

lemma allowance (i) : 2^r i*q i ≤ t i^(29*(2*v i*(b i*a i))) := by
  have hp := vp i
  have h1 : q i ≤ 2^r i := by
    have hu := Nat.lt_two_pow_self (n:=L i)
    rw [ident] at hu
    have h2 : L i+1 ≤ r i := by
      have hh := Nat.pow_le_pow_right hp (by decide : 1 ≤ 3)
      rw [pow_one] at hh
      unfold r; omega
    rw [show q i = 2^(L i+1) by rw [pow_succ,ident]; unfold q; ring]
    exact Nat.pow_le_pow_right (by decide) h2
  refine (Nat.mul_le_mul_left _ h1).trans ?_
  rw [←pow_add]
  refine le_trans ?_ (Nat.pow_le_pow_left (logt i).1 _)
  rw [←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have he := congrArg (fun x => x*v i^2) (ratio i)
  unfold r b a; ring_nf at he ⊢; omega

lemma scale (i) : Factory (M i) (q i) (Fixed.dist i) (L i) (d i) (e i) (z i)
    (j i) (y i) (t i) (v i) (R i) (b i) (a i) (g i) (E i) (u i) (d i) (r i) := by
  have hv := vp i
  have hs := sp i
  have he := ep i
  have hvv : v i ≤ v i^2 := Nat.le_self_pow (by decide) _
  have vs := Nat.le_mul_of_pos_left (v i^2) hs
  have hL := lower i
  have h0 := lp i
  have hv' := Nat.two_pow_pos (s i)
  have hl : 2^L i ≤ 2^s i := Nat.pow_le_pow_right (by decide) hL.le
  rw [ident] at hl
  have ht : 17 ≤ t i := by unfold t; rw [mul_assoc]; omega
  constructor
  · exact hv
  · exact Nat.mul_pos (Nat.two_pow_pos _) he
  · unfold R; omega
  · unfold d s; omega
  · change 2^160*R i ≤ 16^s i
    refine le_trans ?_ (Nat.pow_le_pow_left (by decide : 2 ≤ 16) _)
    unfold R; omega
  · unfold M z; ring_nf; omega
  · unfold z y R; ring_nf; omega
  · rw [ident]; unfold R r z; ring_nf; omega
  · rw [ident]; unfold q; ring_nf; omega
  · unfold y; positivity
  · rw [dist]; unfold y R
    have : 0 < v i^3 := by positivity
    ring_nf; omega
  · have hh : M i*d i/t i ≤ 2^200*v i := by
      apply Nat.div_le_of_le_mul
      unfold M d t; ring_nf; omega
    rw [ident]; unfold q; omega
  · unfold q t e M; ring_nf; omega
  · exact ht
  · unfold t; rw [mul_assoc]; omega
  · unfold t b; ring_nf; omega
  · have hn : s i*E i ≤ s i^2*E i := Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
    have h1 : 2^80*E i ≤ v i := by
      have h := ratio i
      rw [mul_assoc] at h
      have := Nat.le_mul_of_pos_left (E i) hs
      omega
    have h2 := Nat.mul_le_mul_left (s i*v i) h1
    unfold b a t; ring_nf at h2 ⊢; omega
  · exact Nat.mul_pos he (Nat.mul_pos (by decide) hv)
  · have h1 := Nat.le_mul_of_pos_left (v i*E i) hs
    unfold g R b a; ring_nf at h1 ⊢; omega
  · unfold u b a; ring_nf; omega
  · exact allowance i
  · apply Scales.width (T:=2^s i) rfl (by omega) (logt i).2
    exact (show 2*v i ≤ 2^s i by omega).trans (Nat.le_self_pow (by decide) _)
  · have : 0 < v i^2 := by positivity
    unfold q R u e d M; ring_nf; omega

#print axioms scale
end
end Astra.Finite.Cubic
