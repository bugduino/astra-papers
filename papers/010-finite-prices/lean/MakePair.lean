import DualBlocks
import DecodeBlocks
namespace Astra.Finite
noncomputable section
open Classical Finset
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000
namespace Packed
open Bank Cert
variable {i C l o : ℕ}

def Setup.makePair (s : Setup i) (hc : multiplier 256 ≤ (2:ℤ)^C)
    (hi : Fits C l i) (ho : Fixed.factor l * Fixed.dist o ≤ l) (x : X i) :
    Pairing s l o x := by
  have ht := (caps s.big hc).1
  have hb := (caps s.big hc).2.1
  have hw := (caps s.big hc).2.2
  have hm := (Fixed.half ho).1
  have hn := (Fixed.half ho).2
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
  refine Build.couple (Build.bank (Fixed.relabeled s.order) (Fixed.re_cap s.order) (s.routes x.1)
    (s.batch x) (W C i) ht hb) (Build.groups (Fixed.fixed o) (Fixed.capacity o))
    (Build.toBank (200*i) (W C i)) Build.toGroup
    (Build.toBank_eq (Fixed.relabeled s.order) (Fixed.re_cap s.order) (s.routes x.1)
      (s.batch x).data (scale s.big).wide)
    (Build.toGroup_eq (Fixed.fixed o) (Fixed.capacity o))
    (mixed_agree (Fixed.relabeled s.order) (Fixed.re_cap s.order) (s.routes x.1) (s.batch x).data (scale s.big).wide hw)
    (bin_agree (Fixed.fixed o) (Fixed.capacity o)) ?_ ?_
  · rw [Fintype.card_fin,he]; exact h1
  · rw [he]; exact h2
#print axioms Setup.makePair
end Packed
end
end Astra.Finite
