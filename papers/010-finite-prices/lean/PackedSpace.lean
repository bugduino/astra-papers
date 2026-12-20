import PackedFactory
namespace Astra.Finite.Packed
noncomputable section
set_option exponentiation.threshold 2048
set_option synthInstance.maxSize 4096
open Classical Finset Bank Cert
variable {i : ℕ}

abbrev Root (i : ℕ) := Fixed.Labels (ix i)
abbrev I (i : ℕ) := Fin (M i)
abbrev Address (i : ℕ) := Fin (F i) × Ternary.Address (2*j i)
abbrev X (i : ℕ) := Header (M i) (D i) (L i) (U i) (Address i)
abbrev Rows (i : ℕ) := Root i ⊕ Row (Q i) (F i) (A i)
abbrev P (i : ℕ) := Prefix (Root i) (Q i) (F i) (A i) (w i)
def bound (i : ℕ) := max 1 (2^w i)

lemma groups (i) : 2048*Fintype.card (Root i) = 30*M i := by
  rw [Fixed.number,count,H]; ring

lemma num (i) : Fintype.card (P i) =
    Fintype.card (Root i)*15 + Fintype.card (Row (Q i) (F i) (A i))*w i := by
  rw [Fintype.card_sum]; congr 1 <;> rw [Fintype.card_prod,Fintype.card_fin]
lemma room (hi : 2^100 ≤ i) : Fintype.card (P i)*2 ≤ M i := by
  have hh := Nat.mul_le_mul_right (i^6*n i^2*v i)
    (show 2^200 ≤ i^2 from (by exact le_trans (by decide) (Nat.pow_le_pow_left hi 2)))
  have ht : 60*Fintype.card (Root i) ≤ M i := by linarith only [groups i, Nat.zero_le (M i)]
  have hm := (meter hi).1
  rw [num]
  have hr : Fintype.card (Row (Q i) (F i) (A i)) = F i*(Q i*A i) := by simp [Row]
  rw [hr]
  unfold F A Q w; unfold s at hm
  ring_nf at hh hm ⊢
  omega

lemma rows (hi : 2^100 ≤ i) : Fintype.card (Rows i) ≤ M i := by
  have hh := room hi
  rw [num] at hh
  rw [Fintype.card_sum]
  have hw : 1 ≤ w i := by unfold w; omega
  have := Nat.le_mul_of_pos_right (Fintype.card (Row (Q i) (F i) (A i))) hw
  omega
lemma w_le (hi : 2^100 ≤ i) : w i ≤ M i := by
  have hp : 0 < i := by omega
  have := Nat.le_self_pow (by decide : 8 ≠ 0) i
  have h := (meter hi).1
  unfold s at h
  have := Nat.le_mul_of_pos_right (i^8) (Nat.mul_pos (pow_pos (np i) 2) (vp i))
  rw [mul_assoc (i^8)] at h
  unfold w; omega
lemma limits (hi : 2^100 ≤ i) :
    Limits (Fintype.card (I i)) (Fintype.card (P i)) (H i) (n i) (R i) (G i)
      (steps i) (rare i) (r i) := by
  have hp : 0 < i := by omega
  have hn := np i
  have hm := (meter hi).1
  have hc := count i
  have hd : M i ≤ 16*steps i := by
    have := mp i
    unfold steps; omega
  have sm : G i ≤ 128*s i := by
    have := Nat.mul_le_mul_right (n i^2) (Nat.pow_le_pow_right hp (show 4 ≤ 8 by decide))
    have hv := Nat.le_mul_of_pos_right (i^8*n i^2) (vp i)
    unfold G R K s; ring_nf at this ⊢; omega
  rw [Fintype.card_fin]
  constructor
  · omega
  · exact (scale hi).gp
  · exact np _
  · exact le_rfl
  · exact Nat.mul_le_mul_left _ (s_n hp)
  · unfold r; omega
  · have hh : 2*16*(r i + 3*(10*r i)) ≤ H i := by unfold r; omega
    have h1 := Nat.mul_le_mul hd hh
    ring_nf at h1 ⊢; omega
  · have hh := room hi
    unfold steps r; omega

lemma packing (hi : 2^100 ≤ i) : Nonempty (Ternary.Packing (Q i) (K i) (A i) (2*j i)) := by
  apply Ternary.pack_exists
  · rw [Fintype.card_fin]
    exact le_trans (Nat.mul_le_mul_right _ (by omega : 2 ≤ 2^14*i)) (many hi)
  · have he := Nat.pow_le_pow_left (CNF.width_ok i).le 4
    rw [Fintype.card_fin,j,add_assoc,pow_add,← n,mul_comm (n i),K,←mul_assoc]
    apply Nat.mul_le_mul_right
    rw [pow_add]
    refine Nat.mul_le_mul (by decide) (he.trans ?_)
    rw [←pow_mul,mul_comm]
    exact Nat.pow_le_pow_left (by decide) _
  · rw [Fintype.card_fin]
    exact le_trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _
      (pow_pos (by omega : 0 < i) 3))) (Bank.slots hi)
end
end Astra.Finite.Packed
