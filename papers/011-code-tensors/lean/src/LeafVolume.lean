import LeafWiring
import SurfaceMass
import SurfaceFlux
noncomputable section
namespace Candidate.Row
open Finset
open scoped Classical

namespace Dual
variable {J A : Type} [Fintype J] [AddCommGroup A] [Fintype A]
instance (H : AddSubgroup (J → A)) : Fintype (checks H) := by
  unfold checks; infer_instance
end Dual

namespace Plan
variable {R A : Type} [Fintype R] [DecidableEq R] [AddCommGroup A] [Fintype A]
  [DecidableEq A] {S P I : R → Type} [∀ i, AddCommGroup (S i)]
  [∀ i, AddCommGroup (P i)] [∀ i, Fintype (S i)]
  (F : ∀ i, Plan A (S i) (P i) (I i)) {r : ℕ}
variable [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
open Net

abbrev Digits (I : R → Type) := Σ i, I i

theorem volume (ha : ∀ i, (F i).additive) (M : LinearHalf R A r)
    (hq : 1 < Fintype.card A) (o : Digits I ↪ ℕ) :
    ∃ D : Finset (Digits I),
      Fintype.card A ^ D.card = Fintype.card A ^ r * Fintype.card (∀ i, S i) ∧
      ∀ (m : ℕ) (C : HalfCode R A r)
      (a : (Digits I → Fin m) → (Digits I → A))
      (b : (Digits I → Fin (m+1)) → (Digits I → A)),
        let f := fun t x => signal F C x - a t
        let g := fun v y => Dual.port (support F ha M) y - b v
        Function.Bijective (inputs edge f g D) ∧
        ∀ s : Legal edge f g → ℂ, (∀ z, ‖s z‖ = 1) →
          mass (boundarySum edge f g s) =
            (Fintype.card A : ℝ)^(((m+1)^Fintype.card (Digits I) - m^Fintype.card (Digits I)) *
            (Fintype.card (Digits I) - D.card)) := by
  obtain ⟨D,hg,hf⟩ := opposite F ha M hq o
  have K := Fintype.card_congr (Equiv.ofBijective _ (hf M.toHalfCode 0).2)
  rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_prod,M.toHalfCode.word_count] at K
  refine ⟨D,K.symm,?_⟩
  intro m C a b f g
  have hc : Nonempty ↥C.words := Fintype.card_pos_iff.mp
    (by rw [C.word_count]; exact pow_pos (by omega) _)
  have H : UniqueInputs edge f g D := fun e => solve edge f g D o
    (fun t => (hf C (a t)).2) (fun v => hg (b v)) e edge_inj (time o) (precedes o)
  refine ⟨input_bijective _ _ _ _ H,?_⟩
  intro s hs
  rw [signed_mass _ _ _ _ H s hs,box_count]
end Plan
end Candidate.Row
