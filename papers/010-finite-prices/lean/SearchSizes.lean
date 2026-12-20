import CheckWord
namespace Astra.Finite
noncomputable section
open Classical Finset
set_option exponentiation.threshold 2048
variable {i l C N : ℕ}

namespace Packed
open Bank
def bounded (C l i : ℕ) := 2^600*s i ≤ 2^84*(2*l) ∧ Fits C l i

theorem short_search (C l : ℕ) : index C l = Nat.findGreatest (bounded C l) (2*l) := by
  have eq : bounded C l = Fits C l := by
    funext j
    refine propext ⟨And.right,fun fit => ⟨?_,fit⟩⟩
    have hh := (meter fit.1).1
    have hm := fit.2.2.1
    rw [show (600:ℕ) = 84+516 by decide,pow_add,mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  unfold index
  congr; exact eq.symm

lemma run_scale (hi : Fits C l i) :
    2^600*s i ≤ 2^85*l ∧
    2^(2*j i) ≤ (2*l)^4 ∧ 4^(2*j i) ≤ (2*l)^8 ∧
    512^(200*i) ≤ (2*l)^2 ∧ U i ≤ 2^110*(2*l)^2 ∧
    D i*L i ≤ (2*l)^2 ∧ M i ≤ 2*l := by
  have hm : M i ≤ 2*l := by have := hi.2.2.1; omega
  have hh := (meter hi.1).1
  obtain ⟨_,hv,hd,hl⟩ := base hi.1
  have hv' : 2^L i ≤ 2*l := by rw [vpow]; omega
  have hj : 2*j i ≤ L i*4 := by have := jle hi.1; unfold L; omega
  have h : 2^(2*j i) ≤ (2*l)^4 := by
    refine (Nat.pow_le_pow_right (by decide : 0 < 2) hj).trans ?_
    rw [pow_mul]; exact Nat.pow_le_pow_left hv' _
  have hs : s i ≤ 2*l := (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans (hh.trans hm)
  have he : i ≤ 2*l := by unfold L at hl; omega
  have hk : i^8*n i^2 ≤ s i := Nat.le_mul_of_pos_right _ (vp i)
  refine ⟨?_,h,?_,?_,?_,?_,hm⟩
  · have := Nat.mul_le_mul_left (2^84) (hh.trans hm)
    ring_nf at this ⊢
    exact this
  · rw [show (4:ℕ) = 2^2 by decide,←pow_mul,mul_comm 2 (2*j i),pow_mul,
        show (8:ℕ) = 4*2 by decide,pow_mul (2*l)]
    exact Nat.pow_le_pow_left h _
  · rw [show (512:ℕ) = 2^9 by decide,←pow_mul]
    refine le_trans ?_ (Nat.pow_le_pow_left hv' 2)
    rw [←pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    unfold L; omega
  · have hh' : 2^516*(i^8*n i^2) ≤ 2*l := (Nat.mul_le_mul_left _ hk).trans (hh.trans hm)
    refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_left (2^110) (Nat.mul_le_mul hh' he) |>.trans (le_of_eq (by rw [pow_two (2*l)] : 2^110*(2*l*(2*l)) = 2^110*(2*l)^2)))
    unfold U; ring
  · rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
#print axioms short_search
#print axioms run_scale
end Packed

namespace Cubic
lemma run_scale (hi : 4096*M i ≤ N) :
    d i*L i ≤ N ∧ t i ≤ N ∧ 2^L i ≤ N := by
  have hh := (room i).2
  have hv := high i
  have ht := Nat.mul_le_mul_right (v i^2) hv
  rw [←pow_succ'] at ht
  have hl := Nat.le_self_pow (by decide : 3 ≠ 0) (v i)
  rw [ident]
  unfold M at hi hh
  norm_num only [show 2+1 = (3:ℕ) by rfl] at ht
  unfold t; rw [mul_assoc]; omega
#print axioms run_scale
end Cubic
end
end Astra.Finite
