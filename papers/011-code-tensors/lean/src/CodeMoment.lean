import CodeSlices
import CodeMass

/-! The density is fixed for the entire code before the split, phases,
and rejection choices. Both the fourth moment and the loss bound use
the same product law at every permitted prefix length. -/
noncomputable section
namespace Candidate.HalfCode
open Finset
open scoped Classical
variable {R Q : Type} [Fintype R] [DecidableEq R] [Fintype Q] [DecidableEq Q] [Nonempty Q]
variable {r t : ℕ} (C : HalfCode R Q r) {I : Finset R}

theorem code_moment (ht : 1 ≤ t) (hi : I.card+t=r) (hj : 0 < I.card)
    (N : R → ℝ) (lower : ∀ i ∈ I, 1 ≤ N i) (upper : ∀ i ∈ I, N i ≤ Fintype.card Q) :
    ∃ p : Mask.Law, (∏ i ∈ I, p.θ * N i) = 1 ∧
    ∀ (u : R → Q → ℂ), (∀ i ∈ I, mass (u i) = 1) →
    (∀ i ∈ I, ∀ b, ‖u i b‖^2 * N i ≤ 4) →
    ∀ (z : ↥C.words → ℂ), (∀ w, ‖z w‖ =
      (Real.sqrt ((Fintype.card Q : ℝ)^t))⁻¹ * block u I w.val) →
    ∀ {n : ℕ}, n ≤ I.card → ∀ {K L : Finset R} {J : Fin n ↪ R},
    Chart I K L ∅ J r →
    ∀ {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ (K → Q)) (v : Y ≃ (L → Q)),
    let M := C.coded (P := ∅) (fun x => isEmptyElim x) e v z J
    Mask.energy M = 1 ∧ Mask.momentCost p M ≤ 12^I.card / Fintype.card Q ∧
      ∀ (P : Mask.sample Q n → Reject (X × Y)) (D : Mask.sample Q n → X × X → ℂ),
        (∀ h, (P h).cut = onLetters (D h)) →
        ∀ {B : ℝ}, 0 ≤ B → (∀ h, mass (D h) ≤ B) →
          mass ((Reject.history P).cut (Mask.historyState p M)) ^ 2 ≤
            B * (12^I.card / Fintype.card Q) := by
  obtain ⟨p,hp,hn⟩ := Mask.density_law I hj N lower upper
  refine ⟨p,hn,?_⟩
  intro u unit cap z hz n hjn K L J shape X Y _ _ e v M
  have hw (i) (h : i ∈ I) := zero_le_one.trans (lower i h)
  have he : Mask.energy M = 1 :=
    (C.coded_energy _ e v z (by omega) shape).trans (C.weight_mass z hi u unit hz)
  have hl : Mask.OpSlices p n M (4^I.card / Fintype.card Q) := by
    simpa only [card_empty,pow_zero,one_mul] using
      C.all_leaves p ht hi hp N hw hn.ge u unit cap z hz shape
        (fun x => isEmptyElim x) e v
  have hc := Mask.op_to_slices p M (by positivity) hl
  exact ⟨he,Mask.fourth_bound p M hjn he hc,
    fun P D ha _ hb hs => Mask.row_budget p M hjn he hc P D ha hb hs⟩

end Candidate.HalfCode
