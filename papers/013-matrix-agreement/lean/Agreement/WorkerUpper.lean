import Agreement.BlockRule
import Agreement.Interpolation

namespace Agreement
noncomputable section
open Finset Module
open scoped Matrix Classical
variable {F V : Type} [Field F] [Fintype F] [Ring V] [Algebra F V] {n N : ℕ}

/-- Encode before the responding set is known. Each ordered subset of
at least 2r−1 responders has its own linear decoder. -/
theorem erasures (F V : Type) [Field F] [Fintype F] [Ring V] [Algebra F V]
    (n N : ℕ) (hN : 2*ordinaryRank F n-1 ≤ N) (hq : N ≤ Fintype.card F) :
    ∃ (A B : Fin N → Mat V n → V),
    ∀ t : ℕ, 2*ordinaryRank F n-1 ≤ t → ∀ e : Fin t ↪ Fin N,
    ∃ L : (Fin t → V) →ₗ[F] Mat V n, ∀ X Y, L (fun k => A (e k) X * B (e k) Y) = X*Y := by
  let r := ordinaryRank F n
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin r) ≤ Fintype.card F by rw [Fintype.card_fin]; unfold r; omega)
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin N) ≤ Fintype.card F by simpa using hq)
  obtain ⟨A,B,L,hL⟩ := exact_blocks F V n
  refine ⟨fun j X => codeAt a (u j) (fun i => A i X),
          fun j Y => codeAt a (u j) (fun i => B i Y),?_⟩
  intro t ht e
  let v : Fin t → F := u ∘ e
  let D : (Fin t → V) →ₗ[F] (Fin r → V) := LinearMap.pi fun i => codeMap v (a i)
  refine ⟨L.comp D,?_⟩
  intro X Y
  rw [LinearMap.comp_apply,← hL X Y]
  apply congrArg L
  funext i
  exact interpolate_products a a.injective v (u.injective.comp e.injective) ht
    (fun j => A j X) (fun j => B j Y) i
end
end Agreement
