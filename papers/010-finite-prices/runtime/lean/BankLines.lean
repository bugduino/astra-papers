import LineBridge
import BankTap
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16000
variable {α : Type} {Γ : Ctx α} {i o l B : α → ℕ}
open Astra.Cert Astra.Finite.Packed
attribute [local irreducible] Packed.U Packed.F Packed.A Packed.Q Packed.L Packed.K Packed.M Packed.D Bank.j Astra.Finite.orderedLines

def MatRead {k t b : α → ℕ} (Γ : Ctx α) (m : ∀ x, LinesAt (k x) (t x) (b x)) : Prop :=
  Lines Γ (fun x => (m x).c) (fun x => (m x).d)

lemma orderMat {k t b : α → ℕ} (ht : Fast Γ t) (st : Small Γ t)
    (kp : ∀ x, 0 < k x) (tp : ∀ x, 0 < t x) (hb : ∀ x, b x ≤ t x)
    (kt : ∀ x, k x ≤ t x) (hp : ∀ x, 17 ≤ t x) :
    MatRead Γ (fun x => orderedLines (kp x) (tp x) (hb x) (kt x) (hp x)) :=
  orderTime ht st kp tp hb kt hp

lemma matBank (z : SatDim Γ i) :
    MatRead Γ (fun x => (Packed.scale (z.big x)).matrices) :=
  @orderMat α Γ (fun x => K (i x)) (fun x => Packed.U (i x)) (fun x => F (i x)) z.t.length z.t.bound
    (fun x => (Packed.scale (z.big x)).kp) (fun x => z.t.pos x)
    (fun x => (Nat.le_mul_of_pos_right _ (Packed.scale (z.big x)).ap).trans
      (Packed.scale (z.big x)).ba) (fun x => (Packed.scale (z.big x)).kt)
    (fun x => (Packed.scale (z.big x)).scale)

theorem bankLines (z : SatDim Γ i) :
    Lines Γ (fun x => (Packed.canonical (z.big x)).c) (fun x => (Packed.canonical (z.big x)).f) :=
  matBank z
end
end PriceTime
