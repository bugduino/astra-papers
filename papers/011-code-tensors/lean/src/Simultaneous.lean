import ReadingSpace
import Recover
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {R A V : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]
  [Fintype V] [DecidableEq V] {r t s K D : ℕ} {I : Finset R} {ε : ℝ}
  {B : I → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  {C : HalfCode R A r}

theorem ProjectedComparison.lower (H : ProjectedComparison C I s K D ε)
    (ht : I.card+t=r) (he : 0 ≤ ε) (u : V → I → A → ℂ)
    (hu : Ortho (fun i => pure (u i))) (v : ArrayOn ↥I A)
    (hv : v ∈ generated (fun i => pure (u i))) (z : ArrayOn ↥Iᶜ A)
    (hz : z ∈ closure (Joined s K (Partitions D))) :
    (1-Fintype.card V*ε) * (Fintype.card A : ℝ)^t * mass v ≤
      mass (C.contract I v - z) := by
  obtain ⟨c,rfl⟩ := hv
  obtain ⟨T,hd,hT⟩ := C.extra_exists I (by omega)
  have f : (Fintype.card (T → A) : ℝ) = (Fintype.card A : ℝ)^t := by
    rw [Fintype.card_fun,Fintype.card_coe,Nat.cast_pow,show T.card=t by omega]
  rw [C.contract_eq hd hT,← f]
  apply (C.cut hd hT).near_isometry hu c he
  intro i
  have E := H (u i) _ hz
  have M : mass (pure (u i)) = 1 := by
    apply Complex.ofReal_injective
    rw [← cross_self,Complex.ofReal_one]
    exact (hu i i).trans (if_pos rfl)
  rw [C.contract_eq hd hT,Cut.up_mass,M,mul_one] at E
  exact (pow_le_pow_left₀ (norm_nonneg _) (cross_le _ _) 2).trans E

theorem ProjectedComparison.recover (H : ProjectedComparison C I s K D ε)
    (ht : I.card+t=r) (he : 0 ≤ ε) (u : V → I → A → ℂ)
    (hu : Ortho (fun i => pure (u i))) (W : Submodule ℂ (ArrayOn ↥Iᶜ A))
    (hw : ∀ w ∈ W, w ∈ closure (Joined s K (Partitions D)))
    (hk : 0 < (1-Fintype.card V*ε) * (Fintype.card A : ℝ)^t) :
    ∃ L : ArrayOn ↥Iᶜ A →ₗ[ℂ] ArrayOn ↥I A,
        (∀ v ∈ generated (fun i => pure (u i)), ∀ z ∈ W, L (C.contract I v + z) = v) ∧
        ∀ y, (1-Fintype.card V*ε) * (Fintype.card A : ℝ)^t * mass (L y) ≤ mass y := by
  apply recover_linear (C.contractLinear I) _ W hk
  intro v hv z hz
  have E := H.lower ht he u hu v hv (-z) (hw _ (W.neg_mem hz))
  rw [sub_neg_eq_add] at E
  exact E
end Candidate
