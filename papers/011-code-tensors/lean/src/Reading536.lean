import SpanCost
import ProductBasis
import Equivalence
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {R A V W : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]
  [Fintype V] [DecidableEq V] [Fintype W] {r t s K : ℕ} {I : Finset R} {ε : ℝ}

def Reads (C : HalfCode R A r) (I : Finset R) (s K : ℕ) (ε : ℝ) :=
  ∀ (u : I → A → ℂ) (z : ArrayOn ↥Iᶜ A), z ∈ closure {x | Arithmetic s K x} →
    overlap (C.contract I (pure u)) z ^ 2 ≤ ε * mass (C.contract I (pure u)) * mass z

theorem Reads.simultaneous {C : HalfCode R A r} (H : Reads C I s K ε)
    (ht : I.card+t=r) (he : 0 ≤ ε) (u : V → I → A → ℂ)
    (hu : Ortho (fun i => pure (u i))) (c : V → ℂ)
    (x : W → ArrayOn ↥Iᶜ A) (hx : ∀ i, x i ∈ closure (individual ↥Iᶜ A s))
    (size : Fintype.card W ≤ K) (l : W → ℂ) :
    let v := mix (fun i => pure (u i)) c
    (1-Fintype.card V*ε) * (Fintype.card A : ℝ)^t * mass v ≤
      mass (C.contract I v - mix x l) := by
  obtain ⟨T,hd,hT⟩ := C.extra_exists I (by omega)
  have f : (Fintype.card (T → A) : ℝ) = (Fintype.card A : ℝ)^t := by
    rw [Fintype.card_fun,Fintype.card_coe,Nat.cast_pow,show T.card=t by omega]
  intro v
  rw [C.contract_eq hd hT,← f]
  apply (C.cut hd hT).near_isometry hu c he
  intro i
  have E := H (u i) _ (mix_closure size x hx l)
  have M : mass (pure (u i)) = 1 := by
    apply Complex.ofReal_injective
    rw [← cross_self,Complex.ofReal_one]
    exact (hu i i).trans (if_pos rfl)
  rw [C.contract_eq hd hT,Cut.up_mass,M,mul_one] at E
  exact (pow_le_pow_left₀ (norm_nonneg _) (cross_le _ _) 2).trans E

end Candidate
