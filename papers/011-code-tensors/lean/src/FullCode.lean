import Relabel

/-! No change in supports or norms in the full-code application. -/
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {R Q : Type} [Fintype R] [DecidableEq R] [Fintype Q] [DecidableEq Q] {r : ℕ}

def FullBound (C : HalfCode R Q r) (s L : ℕ) (ε : ℝ) :=
  ∀ y : ArrayOn R Q, y ∈ closure {x | Arithmetic s L x} →
    overlap (codeArray C) y ^ 2 ≤ ε * mass (codeArray C) * mass y

variable (C : HalfCode R Q r) {I T : Finset R}

omit [Fintype Q] in
theorem HalfCode.contract_eye (I : Finset R) (a : R → Q) :
    C.contract I (fun b => Cut.eye (I → Q) (readRows I a,b)) (readRows Iᶜ a) =
      codeArray C a := by
  have E (w : ↥C.words) :
      (if C.read Iᶜ w = readRows Iᶜ a then Cut.eye (I → Q) (readRows I a,C.read I w) else 0)
          = if w.val = a then 1 else 0 := by
    have eq : w.val = a ↔ C.read I w = readRows I a ∧ C.read Iᶜ w = readRows Iᶜ a := by
      rw [← (pairLabels I).injective.eq_iff]
      exact Prod.mk.injEq _ _ _ _ |>.to_iff
    simp only [Cut.eye,eq]
    by_cases h : C.read I w = readRows I a <;> by_cases k : C.read Iᶜ w = readRows Iᶜ a <;>
      simp [h,k]
    exact Ne.symm h
  unfold HalfCode.contract
  simp_rw [E]
  by_cases h : a ∈ C.words
  · rw [sum_eq_single (⟨a,h⟩ : ↥C.words)]
    · simp [codeArray,h]
    · intro w _ hw
      exact if_neg (fun e => hw (Subtype.ext e))
    · simp
  · rw [sum_eq_zero]
    · simp [codeArray,h]
    · intro w _
      have hwa : w.val ≠ a := fun e => h (e ▸ w.property)
      simp [hwa]

variable (dis : Disjoint I T) (sz : I.card + T.card = r)

theorem HalfCode.indicator_full [Nonempty Q] :
    (C.cut dis sz).indicator ∘ pairLabels I = codeArray C := by
  ext1 a
  have h := C.contract_eye I a
  rw [C.contract_eq dis sz] at h
  exact h

theorem pair_bound [Nonempty Q] {s L : ℕ} {ε : ℝ} (h : FullBound C s L ε)
    (x : (I → Q) × (↥Iᶜ → Q) → ℂ) (hx : x ∈ closure (sums ↥I ↥Iᶜ Q s L)) :
    overlap (C.cut dis sz).indicator x ^ 2 ≤
        ε * mass (C.cut dis sz).indicator * mass x := by
  have E := h _ (pair_cost I s L hx)
  rw [← C.indicator_full dis sz] at E
  let e := pairLabels (Q := Q) I
  have mass_e (y : (I → Q) × (↥Iᶜ → Q) → ℂ) : mass (y ∘ e) = mass y :=
    e.sum_comp (fun j => ‖y j‖^2)
  have ov (a b : (I → Q) × (↥Iᶜ → Q) → ℂ) : overlap (a ∘ e) (b ∘ e) = overlap a b :=
    e.sum_comp (fun j => ‖a j‖ * ‖b j‖)
  rw [mass_e,mass_e,ov] at E
  exact E

theorem HalfCode.full_compression [AddCommGroup Q]
    (hc : ∀ u ∈ C.words, ∀ v ∈ C.words, u + v ∈ C.words)
    {s L : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : FullBound C s (Fintype.card Q ^ (2*(r-I.card)) * L) ε)
    (x : (I → Q) × (↥Iᶜ → Q) → ℂ) (hx : x ∈ closure (sums ↥I ↥Iᶜ Q s L)) :
    (1-ε) * (Fintype.card Q : ℝ)^I.card ≤
      mass (Cut.eye (I → Q) - (C.cut dis sz).compressCols x) := by
  have ct : Fintype.card (T → Q)^2 = Fintype.card Q ^ (2*(r-I.card)) := by
    rw [Fintype.card_fun,Fintype.card_coe,← pow_mul,show T.card*2 = 2*(r-I.card) by omega]
  rw [← ct] at h
  have cardI : (Fintype.card Q : ℝ)^I.card = (Fintype.card (I → Q) : ℝ) := by
    rw [Fintype.card_fun,Fintype.card_coe,Nat.cast_pow]
  rw [cardI]
  apply Cut.compression_error _ x hε
  apply pair_bound C dis sz h
  exact (C.cut dis sz).projector_cost (C.cut_additive dis sz hc) (C.size_cut sz) s L hx

end Candidate
