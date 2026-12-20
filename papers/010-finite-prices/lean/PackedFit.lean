import PackedScale
namespace Astra.Finite.Packed
noncomputable section
set_option exponentiation.threshold 2048
open Classical Finset Bank
variable {i : ℕ}

lemma rank (hi : 2^100 ≤ i) : 0 < R i ∧ R i ≤ 128*s i := by
  have hp : 0 < i := by omega
  have hn := np i
  constructor
  · unfold R K; positivity
  · unfold R K s; rw [mul_assoc (i^8)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_right hp (by decide))
      ((Nat.le_self_pow (by decide) _).trans (Nat.le_mul_of_pos_right _ (vp i))))

lemma bases (hi : 2^100 ≤ i) : 4*Z i ≤ Y i*R i ∧ 0 < Y i ∧ Y i*R i < H i := by
  obtain ⟨hp,hr⟩ := rank hi
  have hh := enough hi
  have he := Nat.mod_add_div (H i/4) (R i)
  have hl := Nat.mod_lt (H i/4) hp
  have ht := Nat.div_mul_le_self (H i/4) (R i)
  rw [mul_comm (R i)] at he
  unfold Z Y
  exact ⟨by omega,Nat.div_pos (by omega) hp,by omega⟩
lemma entropy (hi : 2^100 ≤ i) : 7*(2^L i*(R i*R i)) + rare i ≤ Z i := by
  have hn := s_n (by omega : 0 < i)
  have hh := enough hi
  have he : 2^L i*(R i*R i) = 2^14*s i := by
    rw [vpow]; unfold R K s; ring
  rw [he]; unfold rare Z; omega
lemma volume (hi : 2^100 ≤ i) : M i*D i ≤ v i * U i := by
  refine (Nat.mul_le_mul (meter hi).2 (Nat.mul_le_mul_left 4096 (heights hi).2)).trans ?_
  unfold s U; ring_nf; omega
lemma gap (hi : 2^100 ≤ i) :
    64*(Q i * (K i*(V i+1)) + R i*((E i+D i)*(5*(M i*(2*n i))))) <
    Q i * R i * (V i+1) := by
  have hi' : 0 < i := by omega
  have hn := np i
  have hv := vp i
  have hd : 1 ≤ D i := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  have hx : M i ≤ v i * U i := (Nat.le_mul_of_pos_right _ hd).trans (volume hi)
  have hm : (E i+D i)*M i ≤ 4*v i * U i := by
    unfold E Q; rw [add_mul,add_mul,one_mul,mul_comm (D i)]
    have hh := Nat.div_mul_le_self (2*v i*U i) (M i)
    have := volume hi
    rw [mul_assoc 4,mul_assoc 2] at *
    omega
  have hh := Nat.mul_le_mul_left (R i*(10*n i)) hm
  have hc : 0 < i^4*n i*v i := by positivity
  unfold R K U Q V at *
  ring_nf at hc hh ⊢
  omega

lemma wide (hi : 2^100 ≤ i) : U i*(2*K i)*(2*U i^100)^4 < 2^w i := by
  apply Scales.width (T:=T i) rfl (bigT hi)
  · have hh : 2^626*i^9 ≤ T i := (le_trans (Nat.mul_le_mul_right _ (by decide)) (tower hi)).trans
      (Nat.pow_le_pow_right (by decide) (by omega : i ≤ 1024*i))
    refine (Nat.mul_le_mul hh (Nat.pow_le_pow_left ((nv i).trans (vt i)) 2)).trans ?_
    rw [←pow_succ']
    exact Nat.pow_le_pow_right (by have := bigT hi; omega) (by decide)
  · rw [K,←mul_assoc]
    refine (Nat.mul_le_mul (small hi (by decide) (by decide)) ((nv i).trans (vt i))).trans ?_
    rw [←pow_two]
    exact Nat.pow_le_pow_right (by have := bigT hi; omega) (by decide)
end
end Astra.Finite.Packed
