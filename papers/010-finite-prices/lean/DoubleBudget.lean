import DoubleCertificate
import FixedFlag
namespace Astra.Finite
noncomputable section
open Classical Finset
set_option synthInstance.maxSize 4096
namespace Fixed
open CNF
variable {i L : ℕ}

lemma half (space : factor L * dist i ≤ L) :
    Fintype.card (Bits i) + 3*count i ≤ 2*L ∧ 2*need L (count i) ≤ L := by
  have he := (Nat.mul_le_mul_right (dist i) (factor_low L)).trans space
  have hc := count_max i
  rw [whole]
  refine ⟨by omega,?_⟩
  have ht := Nat.mul_le_mul_right (stride L) hc
  refine (Nat.mul_le_mul_left 2 (Nat.add_le_add_left ht (front L))).trans (le_trans ?_ space)
  have f := Nat.le_mul_of_pos_right (CNF.width L) (pos i)
  unfold front stride factor
  nlinarith only [f,Nat.zero_le (CNF.width L),Nat.zero_le (dist i),Nat.zero_le (dist i*CNF.width (4*L))]

lemma eventual : ∃ L₀, ∀ L ≥ L₀, factor L * dist 0 ≤ L := by
  obtain ⟨N,hN⟩ := Bank.choose_scale (γ:=0) le_rfl
    (by have := Real.log_pos (by norm_num : (1:ℝ) < 48); positivity) (2^182*dist 0)
  refine ⟨N,fun L h => ?_⟩
  obtain ⟨i,hp,hi,_,B,hb,hw,hw',lim⟩ := hN L h
  have he : 2^182*dist 0 ≤ 2^182*dist 0*(504*i)^180*48^(504*i) :=
    (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hh := (Nat.mul_le_mul_left (64*B*(504*i)) he).trans lim
  have h1 := Nat.mul_le_mul_right (dist 0) hw
  have h2 := Nat.mul_le_mul_right (dist 0) hw'
  have h3 := Nat.le_mul_of_pos_left (dist 0) (show 0 < B*(504*i) by exact Nat.mul_pos hb (by omega))
  unfold factor
  ring_nf at h1 h2 h3 hh ⊢
  omega
end Fixed

namespace Packed
open Bank Cert
variable {i C l o : ℕ}

abbrev Pairing (s : Setup i) (l o : ℕ) (x : X i) :=
  Coupled (s.data x) (Fixed.instanceData o) (CNF.flagged l) (CNF.Fix l)

lemma Setup.pairing (s : Setup i) (hc : multiplier 256 ≤ (2:ℤ)^C)
    (hi : Fits C l i) (ho : Fixed.factor l * Fixed.dist o ≤ l) (x : X i) :
    Nonempty (Pairing s l o x) := by
  obtain ⟨ht,hb,hw⟩ := caps s.big hc
  obtain ⟨hm,hn⟩ := Fixed.half ho
  have h1 : M i + Fintype.card (Fixed.Bits o) + 3*(total C i + Fixed.count o) ≤ 4*l :=
    by have := hi.2.2.1; omega
  have h2 : CNF.need l (total C i + Fixed.count o) ≤ l := by
    have := hi.2.2.2
    unfold CNF.need at *
    rw [add_mul]; omega
  have he : Fintype.card (Prefix (Root i) (Q i) (F i) (A i) (W C i)) =
      Fintype.card (Root i)*15 + F i*(Q i*A i)*W C i := by
    rw [Fintype.card_sum]; refine congrArg₂ Nat.add ?_ ?_
    · rw [Fintype.card_prod,Fintype.card_fin]
    · simp [Row]
  refine double_cert (mixed_cost (Fixed.relabeled s.order) (Fixed.re_cap s.order) (s.routes x.1)
    (s.batch x) (W C i) ht hb) (report_groups (Fixed.fixed o) (Fixed.capacity o))
    (mixed_agree (Fixed.relabeled s.order) (Fixed.re_cap s.order) (s.routes x.1) (s.batch x).data (scale s.big).wide hw)
    (bin_agree (Fixed.fixed o) (Fixed.capacity o)) hi.2.1 ?_ ?_
  · rw [Fintype.card_fin,he]; exact h1
  · rw [he]; exact h2
#print axioms Setup.pairing
end Packed
end
end Astra.Finite
