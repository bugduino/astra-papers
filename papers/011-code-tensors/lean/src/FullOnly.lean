import Absolute551

/-! Isolate the exact special case still required by the compression
argument. The estimate concerns an uncontracted additive code on all
2r coordinates. No comparison for partial word sets occurs here. -/
noncomputable section
namespace Candidate
open Finset
open scoped Classical

def UncompressedAdditive : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ α : ℝ, 0 < α ∧ ∃ h₀ : ℕ,
    ∀ h : ℕ, h₀ ≤ h →
    let r := Nat.sqrt h
    let q := 2 ^ (2*h)
    ∀ [G : AddCommGroup (Fin q)] (C : HalfCode (Fin (2*r)) (Fin q) r), ClosedUnder G C →
      FullBound C ⌊(q : ℝ)^A⌋₊ ⌊(q : ℝ)^(α*r)⌋₊ ((q : ℝ)^(-α*r))

theorem uncompressed_from535 (prior : Goal535) : UncompressedAdditive := by
  intro A hA
  obtain ⟨α,hα,t₀,h₀,_,H⟩ := prior A hA
  refine ⟨α,hα,max h₀ (t₀*t₀),?_⟩
  intro h hh r q G C _
  have hr : t₀ ≤ r := Nat.le_sqrt.mpr (le_trans (le_max_right _ _) hh)
  exact zero_to_full C (H h (le_trans (le_max_left _ _) hh) C r ∅ hr (by simp [r]))

theorem diagonal_from_full (prior : UncompressedAdditive) : Goal551Diagonal := by
  intro A hA
  obtain ⟨α,hα,h₀,H⟩ := prior A hA
  let c := α/8
  have hc : 0 < c := by unfold c; positivity
  have slack : 8*c ≤ α := by unfold c; linarith
  refine ⟨c,hc,h₀,?_⟩
  intro h hh r q R Q G C I T dis sz hadd ht D x hx
  have hq : 1 ≤ q := by unfold q; exact Nat.one_le_pow _ _ (by decide)
  have H0 := @H h hh G C hadd
  have small := projection_budget hq slack ht
  have err := projection_exponent (r := r) hq hc.le slack
  have B := H0.relax small err
  have card : Fintype.card Q = q := Fintype.card_fin _
  have E := C.diagonal_full dis sz hadd
    (ε := (q : ℝ)^((-2*c)*(2*r))) (L := ⌊(q : ℝ)^(c*(2*r))⌋₊)
    (s := ⌊(q : ℝ)^A⌋₊) (by rw [card]; exact B) D x hx
  rw [card] at E
  exact E

theorem absolute_from_full (prior : UncompressedAdditive) : Absolute551 := by
  intro A hA
  obtain ⟨c,hc,h₀,H⟩ := raw_from_diagonal (diagonal_from_full prior) A hA
  refine ⟨c,hc,h₀,?_⟩
  intro h hh r q R Q G C I hi hadd ht D x hx
  obtain ⟨T,dis,sz⟩ := C.extra_exists I hi
  have E := @H h hh G C I T dis sz hadd ht D _ (unpair_cost I _ _ hx)
  have M : onColumns D ((C.cut dis sz).raw (x ∘ (pairLabels I).symm)) =
      C.matrixProduct I D x := by
    funext p
    simp only [onColumns,HalfCode.matrixProduct,HalfCode.adjoint_raw I C dis sz]
  dsimp only at E
  rw [M] at E
  exact E

end Candidate
