import Finite539
import SignedMoving
import LogWidth
noncomputable section
namespace Candidate
open Finset Filter
open scoped Classical

/-- Full signed tests on uncontracted inputs. The arithmetic and
partition terms are added together before taking limits. -/
def SignedMixedMoving : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ β : ℝ, 0 < β ∧ β ≤ 1 ∧ ∃ t₀ h₀ : ℕ,
    ∀ h : ℕ, h₀ ≤ h → ∀ t : ℕ, t₀ ≤ t → t ≤ Nat.sqrt h →
    let q := 2 ^ (2*h)
    ∀ (L : Type) [Fintype L] [DecidableEq L], Fintype.card L = 2*t →
    ∀ x : ArrayOn L (Fin q),
      x ∈ closure (Joined ⌊(q : ℝ)^A⌋₊ ⌊(q : ℝ)^(β*t)⌋₊ (Partitions ⌊(q : ℝ)^β⌋₊)) →
      ∀ᶠ n : ℕ in atTop, SignedCap t (tensorEntries x n)
        (((q : ℝ)^(-β / width t) * (q : ℝ)^t * mass x)^n)

theorem enlarge_joined {s k b s' k' b' : ℕ} (hs : s ≤ s') (hk : k ≤ k') (hb : b ≤ b')
    {R A : Type} [Fintype R] [DecidableEq R] {x : ArrayOn R A}
    (hx : x ∈ closure (Joined s k (Partitions b))) : x ∈ closure (Joined s' k' (Partitions b')) := by
  apply closure_mono _ hx
  intro z hz
  obtain ⟨u,v,⟨ι,fi,f,c1,hu,e1⟩,⟨κ,fk,g,c2,hv,e2⟩,eq⟩ := hz
  refine ⟨u,v,⟨ι,fi,f,c1.trans hk,?_,e1⟩,⟨κ,fk,g,c2.trans hb,hv,e2⟩,eq⟩
  intro i
  obtain ⟨lst,cc,le,ok⟩ := hu i
  exact ⟨lst,cc,le.trans hs,ok⟩

end Candidate
