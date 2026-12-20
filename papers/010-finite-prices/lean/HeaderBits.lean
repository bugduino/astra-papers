import PackedPrices
namespace Astra.Finite.Packed
noncomputable section
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 2048
open Classical Finset Bank
variable {i l C N : ℕ}

lemma base (hi : 2^100 ≤ i) : F i ≤ M i ∧ v i ≤ M i ∧ D i ≤ M i ∧ L i ≤ M i := by
  have hp : 0 < i := by omega
  have hn := np i
  have hv := vp i
  have hu := meter hi
  have hw := w_le hi
  have ht := Nat.le_mul_of_pos_left (v i)
    (Nat.mul_pos (pow_pos hp 8) (pow_pos hn 2))
  have hs : s i = i^8*n i^2*v i := rfl
  have hb : 2^112 ≤ i^3 := (by decide : (2:ℕ)^112 ≤ (2^100)^3).trans (Nat.pow_le_pow_left hi _)
  have he := Nat.mul_le_mul_right (i^5*n i) hb
  have hh := Nat.mul_le_mul_left (i^8) ((Nat.le_self_pow (by decide : 2 ≠ 0) (n i)).trans
    (Nat.le_mul_of_pos_right _ hv))
  have hz : F i ≤ M i := by
    unfold F; have := hu.1; unfold s at this
    ring_nf at hh he this ⊢
    omega
  have hd := (heights hi).2
  have hg := Nat.le_mul_of_pos_right (i^8*n i^2) hv
  have h2 := Nat.le_mul_of_pos_right (i^8) (pow_pos hn 2)
  have := Nat.le_self_pow (by decide : 8 ≠ 0) i
  unfold D L
  omega
lemma address (hi : 2^100 ≤ i) : Fintype.card (Address i) ≤ M i^5 := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  have hv := (base hi).2.1
  rw [←vpow] at hv
  rw [pow_succ']
  apply Nat.mul_le_mul (base hi).1
  refine le_trans ?_ (Nat.pow_le_pow_left hv 4)
  refine le_trans (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) _) ?_
  rw [←pow_mul,←pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by have := jle hi; unfold L; omega)

def headerBound (N : ℕ) := 368*(N*N+1)+1840*N+N*100*N^5
lemma header (hi : 2^100 ≤ i) (hN : M i ≤ N) : Fintype.card (X i) ≤ 2^headerBound N := by
  rw [Fintype.card_prod,Moment.prefix_count,Fintype.card_fun,Fintype.card_fin]
  have hw : U i ≤ 2^N := by
    have hu : U i ≤ 256^(200*i) :=
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))).trans (Packed.radix hi)
    refine hu.trans ?_
    rw [show (256:ℕ) = 2^8 by decide,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by have := w_le hi; unfold w at this; omega)
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left hw 100) _)).trans ?_
  rw [←pow_mul,←pow_mul,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [←mul_assoc N 100]
  refine Nat.add_le_add (le_trans (Moment.prefix_width _ _ _) ?_)
    (Nat.mul_le_mul_left _ ((address hi).trans (Nat.pow_le_pow_left hN _)))
  have hd := (base hi).2.2.1.trans hN
  have hl := (base hi).2.2.2.trans hN
  gcongr
end
end Astra.Finite.Packed
