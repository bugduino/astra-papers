import LetterSpan
import CodeMoment

/-! Eliminating prescribed factors on their last stationary row. The vectors
at that row and the complementary factors may depend on the earlier draws.
There is no independence hypothesis relating them to the reference. -/
noncomputable section
namespace Candidate
open Finset
open scoped ComplexConjugate Classical
variable {X Y H ι : Type} [Fintype X] [Fintype Y] [Fintype H]

namespace Letter

omit [Fintype H] in
theorem choose_matrices {b : ℕ} (s : H → Finset ι) (V : H → ι → X → ℂ)
    (bound : ∀ h, (s h).card ≤ b) :
    ∃ D : H → X × X → ℂ, (∀ h, IsProj (D h)) ∧ (∀ h, mass (D h) ≤ b) ∧
      ∀ h, ∀ i ∈ s h, act (D h) (V h i) = V h i := by
  choose D hp hf hc using fun h => remove_vectors (s h) (V h)
  exact ⟨D,hp,fun h => (hc h).trans (Nat.cast_le.mpr (bound h)),hf⟩

omit [Fintype H] in
theorem kills_sum (s : Finset ι) (V : ι → X → ℂ) {D : X × X → ℂ}
    (hd : IsProj D) (fix : ∀ i ∈ s, act D (V i) = V i)
    (W : ι → Y → ℂ) (F : X × Y → ℂ) :
    (projector D hd).keep (fun p => F p + ∑ i ∈ s, V i p.1 * W i p.2) =
      (projector D hd).keep F := by
  funext p
  have E (i) (hi : i ∈ s) :
      ∑ j, D (p.1,j) * (V i j * W i p.2) = V i p.1 * W i p.2 :=
    congrFun (fixes_scaled (fix i hi) (W i)) p
  have h : ∑ j, ∑ i ∈ s, D (p.1,j) * (V i j * W i p.2) =
      ∑ i ∈ s, V i p.1 * W i p.2 := by rw [sum_comm]; exact sum_congr rfl E
  simp only [Reject.keep,projector,Pi.sub_apply,onLetters,mul_add,mul_sum,sum_add_distrib,h]
  ring

theorem eliminate {b : ℕ} (s : H → Finset ι) (V : H → ι → X → ℂ)
    (bound : ∀ h, (s h).card ≤ b) (ref : H × (X × Y) → ℂ) {B : ℝ}
    (cost : ∀ (P : H → Reject (X × Y)) (D : H → X × X → ℂ),
      (∀ h, (P h).cut = onLetters (D h)) → (∀ h, mass (D h) ≤ b) →
      mass ((Reject.history P).cut ref) ^ 2 ≤ B) :
    ∃ D : H → X × X → ℂ, ∃ hp : ∀ h, IsProj (D h),
      (∀ h, mass (D h) ≤ b) ∧
      mass ((Reject.history (fun h => projector (D h) (hp h))).cut ref)^2 ≤ B ∧
      ∀ (W : H → ι → Y → ℂ) (F : H → X × Y → ℂ) h,
        (projector (D h) (hp h)).keep (fun p => F h p + ∑ i ∈ s h, V h i p.1 * W h i p.2) =
          (projector (D h) (hp h)).keep (F h) := by
  obtain ⟨D,hp,hc,hf⟩ := choose_matrices s V bound
  exact ⟨D,hp,hc,cost _ D (fun _ => rfl) hc,
    fun W F h => kills_sum (s h) (V h) (hp h) (hf h) (W h) (F h)⟩

end Letter
end Candidate
