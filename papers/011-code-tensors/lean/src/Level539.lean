import MaskedLevel
import CodeAdaptive
noncomputable section
namespace Candidate
open Finset Mask
open scoped Classical ComplexConjugate
variable {R A : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A] [Nonempty A]
  {I L : Finset R} {r t d : ℕ} {J : Fin I.card ↪ R}

def levelCost (j t b d q : ℕ) (v : ℝ) :=
  2 * (j * Real.sqrt (b * (12^j / (q:ℝ))) +
    2 * (((d:ℝ)+1)^2 * (4^j / (q:ℝ)^t) * v + (2:ℝ)^(2*t)*2^j/d))

namespace HalfCode
variable (M : HalfCode R A r)
theorem level539 (ht : 1 ≤ t) (hi : I.card+t=r) (hj : 0 < I.card)
    (S : R → Finset A) (non : ∀ i ∈ I, (S i).Nonempty)
    (b : ℕ) (sets : Fin b → Fin I.card → Prop) (active : ∀ i, ∃ k, sets i k)
    (F : Fin b → labels A I.card → ℂ) (hf : ∀ i, localOn (sets i) (F i)) :
    ∃ p : Law, ∃ v : Plan A I.card, Allowed p b v ∧
      (∀ ω i (g : labels A I.card → ℂ),
        localOn (fun k => ¬sets i k) g → consume (v ω) (fun a => F i a * g a) = 0) ∧
    ∀ (u : R → A → ℂ), (∀ i ∈ I, mass (u i)=1) →
      (∀ i ∈ I, ∀ b, b ∉ S i → u i b = 0) →
      (∀ i ∈ I, ∀ b, ‖u i b‖^2 * (S i).card ≤ 4) →
    ∀ z : ↥M.words → ℂ,
      (∀ w, ‖z w‖ = (Real.sqrt ((Fintype.card A : ℝ)^t))⁻¹ * block u I w.val) →
    ∀ {L : Finset R} {J : Fin I.card ↪ R}, Remaining I L J r →
    ∀ X : Input A (↥L → A) I.card, ∀ {d : ℕ}, 0 < d → ∀ {w : ℝ}, 0 ≤ w →
      (∀ ω, PartialCap t (fun i => branch p v X (ω,i))
        (w * mass (fun i => branch p v X (ω,i)))) →
      ‖cross (bare (M.target (Equiv.refl (↥L → A)) z J)) (bare X)‖^2 ≤
        levelCost I.card t b d (Fintype.card A) w * mass (bare X) := by
  obtain ⟨p,hp,H⟩ := M.adaptive_code ht hi hj (fun i => (S i).card)
    (fun i h => by dsimp only; exact_mod_cast card_pos.mpr (non i h))
    (fun i _ => by dsimp only; exact_mod_cast card_le_univ (S i))
  obtain ⟨v,hv,kill,G⟩ := H b sets active F hf
  refine ⟨p,v,hv,kill,?_⟩
  intro u unit supp flat z hz L J s X d hd w hw cap
  obtain ⟨h1,h2⟩ := G u unit flat z hz s (Equiv.refl _) X
  have B := M.masked_level s hi rfl S p hp u unit supp flat z hz hd hw (branch p v X) cap
  have E : L.card = 2*t := by have H := s.size; omega
  rw [E] at B
  have A1 := h2.trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (mass_nn _)) (by positivity))
  have A2 := B.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  have T := sq_add_le A1 A2
  rw [sub_add_cancel] at T
  apply T.trans
  unfold levelCost
  exact le_of_eq (by ring)
end HalfCode
end Candidate
