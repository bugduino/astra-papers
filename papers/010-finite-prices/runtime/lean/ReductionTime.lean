import ReductionProof
import ReductionTape
namespace PriceTime.Extension
open Astra Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16000
open Astra.Finite.Cubic
attribute [local irreducible] Cubic.t Cubic.v Cubic.b Cubic.a Cubic.q Cubic.d Cubic.L Cubic.M Cubic.index Cubic.canonical
variable {α : Type} {Γ : Ctx α}

open PriceTime.Binary

/-- A deterministic reduction from the signed clause array to the full
    partial word in radix order. The output alphabet is 0, 1, 2 (star).
    Both truth directions refer to the same table as the price experiment. -/
theorem reduceSAT :
    ∃ s P, Poly P ∧ ∀ x : Instance, ∃ f : ℕ → ℤ,
      Runs s P x f ∧ (∀ i < N x, f i = 0 ∨ f i = 1 ∨ f i = 2) ∧
        (completes x f ↔ ∃ z, CNF.Satisfies x.F z) := by
  obtain ⟨s,P,p,u⟩ := realize part dim construct
  refine ⟨s,P,p,fun x => ?_⟩
  obtain ⟨f,r,e⟩ := u x
  refine ⟨f,r,?_,correct x f e⟩
  intro i hi
  have b := hi.trans_le (dim x).ge
  obtain ⟨j,h⟩ := (@Radix.code (Coord x) _).surjective ⟨i,b⟩
  have a : Radix.key _ j = i := congrArg Fin.val h
  rw [←a,e,part]
  have := trit (prefixBits x) j
  omega

#print axioms reduceSAT
end
end PriceTime.Extension
