import BankViewTime
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16000
variable {α : Type} {Γ : Ctx α} {i o l B : α → ℕ}
open Astra.Cert Astra.Finite.Packed

def joint {i o l : ℕ} (h : Packed.Fits Packed.constant l i)
    (r : Fixed.factor l * Fixed.dist o ≤ l) (x : X i) :=
  (Packed.canonical h.1).makePair Packed.fixed h r x
section
open Astra.Build
variable {I P J D U O Q E Y Z : Type} [Fintype I] [Fintype P]
  [Fintype J] [Fintype D] [Fintype U] [Fintype O] [Fintype Q] [Fintype E]
  [Fintype Y] [Fintype Z]
  {H M T d e l : ℕ} {F : Finset (V J)}
  {A : Data I P D H} {B : Data O Q E M}
variable [Radix I] [Radix O] [Radix Y] [Radix Z]
omit [Fintype P] [Fintype D] [Fintype Q] [Fintype E] in
lemma coupledPositions {f : (I → Bool) → Y → Bool} {g : (O → Bool) → Z → Bool}
    (hf : Block id f d) (hg : Block id g e)
    (u : BitVec P → BitVec Y) (v : BitVec Q → BitVec Z)
    (ua : ∀ x, u (A.report x) = f x) (vb : ∀ y, v (B.report y) = g y)
    (ea : ∀ x y, f x = f y ↔ A.report x = A.report y)
    (eb : ∀ x y, g x = g y ↔ B.report x = B.report y)
    (hn : Fintype.card I + Fintype.card O + 3*((d + Fintype.card Y) + (e + Fintype.card Z)) ≤ 4*l)
    (hl : CNF.need l ((d + Fintype.card Y) + (e + Fintype.card Z)) ≤ l) :
    (∀ i, ((couple hf hg u v ua vb ea eb hn hl).left i).val = l + Radix.key I i) ∧
    (∀ j, ((couple hf hg u v ua vb ea eb hn hl).right j).val =
      l + (Radix.size I + Radix.key O j)) := by
  have hh : Fintype.card ((I ⊕ O) ⊕ Fin (d+e)) ≤ Fintype.card (Fin (4*l)) := by
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]; omega
  constructor
  · intro j
    have e := keyInject hh (.inl (.inl j))
    rw [keyInl,keyInl] at e
    exact congrArg (l + ·) e
  · intro j
    have e := keyInject hh (.inl (.inr j))
    rw [keyInl,keyInr] at e
    exact congrArg (l + ·) e
end
section
variable {i o l : ℕ} (h : Packed.Fits Packed.constant l i)
  (r : Fixed.factor l * Fixed.dist o ≤ l) (x : X i)
lemma located :
    (∀ j : I i, ((joint h r x).left j).val = l + j.val) ∧
    (∀ j : Fixed.Bits o, ((joint h r x).right j).val = l + (M i + Radix.key _ j)) := by
  unfold joint Setup.makePair
  apply coupledPositions
lemma auxSite (j : CNF.Fix l) :
    (joint h r x).aux j = CNF.pins (L:=l) le_rfl j := rfl
end

end
end PriceTime
