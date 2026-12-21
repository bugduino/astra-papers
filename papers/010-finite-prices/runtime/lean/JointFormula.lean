import JointWriter
import LiteralClock
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 120000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16000
variable {α : Type} {Γ : Ctx α} {i o l B : α → ℕ}
open Astra.Cert Astra.Finite.Packed

open Astra.Build
namespace Pins
abbrev Output (i o : ℕ) :=
  Finite.Prefix (Root i) (Q i) (F i) (A i) (Bank.W Packed.constant i) ⊕ Fixed.Output o
def wires (i o : ℕ) :=
  Fintype.card (Root i)*groupCost +
  Ternary.batchCost (Q i) (K i) (Packed.U i) (F i) (2*Bank.j i) (200*i)
    (Bank.W Packed.constant i) + Fintype.card (Fixed.Labels o)*groupCost
def count (i o : ℕ) := wires i o + Fintype.card (Output i o)
lemma number (i o : ℕ) : count i o = Packed.total Packed.constant i + Fixed.count o := by
  have he : Fintype.card (Finite.Prefix (Root i) (Q i) (F i) (A i) (Bank.W Packed.constant i)) =
      Fintype.card (Root i)*15 + F i*(Q i*A i)*Bank.W Packed.constant i := by
    rw [Fintype.card_sum]; refine congrArg₂ Nat.add ?_ ?_
    · rw [Fintype.card_prod,Fintype.card_fin]
    · simp [Row]
  unfold count wires Output Packed.total bankClauses Fixed.count
  rw [Fintype.card_sum,he]; omega

section
variable {i o l B : ℕ} (h : Packed.Fits Packed.constant l i)
    (r : Fixed.factor l * Fixed.dist o ≤ l)
include h r in
lemma space : Fintype.card ((I i ⊕ Fixed.Bits o) ⊕ Fin (wires i o)) ≤ Fintype.card (Fin (4*l)) := by
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
  have z := number i o
  have hm := (Fixed.half r).1
  have hi := h.2.2.1
  unfold count at z; omega
include h r in
lemma room : CNF.need l (count i o) ≤ l := by
  rw [number]
  have hn := (Fixed.half r).2
  have hi := h.2.2.2
  unfold CNF.need at *
  rw [add_mul]; omega

def fields (s : Setup i) (x : Seeds i o l B) : BitVec (Output i o) :=
  Sum.elim (Build.toBank (200*i) (Bank.W Packed.constant i) ((s.data x.1).report x.2.1.1.2))
    (Build.toGroup ((Fixed.instanceData o).report x.2.2.1.2))

def packet (x : Seeds i o l B) : CNF.Formula (4*l) (count i o) :=
  Build.formula (Packed.tree (Packed.canonical h.1) Packed.fixed o x.1)
    (Radix.inject (space h r)) (fields (Packed.canonical h.1) x)

lemma identical (x : Seeds i o l B) :
    CNF.lock (CNF.encode (packet h r x) le_rfl (room h r)) = pinWord h r x := rfl
end
end Pins

end
end PriceTime
