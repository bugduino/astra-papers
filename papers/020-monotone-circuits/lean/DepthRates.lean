import DepthSimulation
import DepthCascade

/-! Mask schedule interface. For a fixed number of cells t₀ in the
chosen part, L is the first fragment length and n the query allowance
for all fragments, prior to the final group of pointers. -/
noncomputable section
namespace Comparison.Depth
open Finset Frag
open scoped Classical

structure Schedule (V B : Type) [Fintype V] [DecidableEq V] [Fintype B]
    (N : ℕ) (R ρ G : ℝ) (t₀ L n : ℕ) : Prop where
  pos : 0 < L
  masks : ∃ (p v t ε : ℝ) (h : Cut 1 v t p) (j : ℕ),
    0 < ε ∧ 4*(j:ℝ)*ε ≤ 1/2 ∧
    (rounds N : ℝ) * 2^24 ≤ p*R ∧
    (∀ (S : Finset V) (Y : Law (V → B)), Pattern G Y S →
      fail (Cut.test 1 v t p) (Post N ρ Y S) ≤ ε) ∧
    Cascade V B N R ρ p (2*((N:ℝ)+1)) ε h t₀ L 1 (cut N (98*L)) j n

def Plans (V B : Type) [Fintype V] [DecidableEq V] [Fintype B]
    (N : ℕ) (R ρ G δ : ℝ) (K t₀ firstLength : ℕ) :=
  ∃ L n, Schedule V B N R ρ G t₀ L n ∧ n ≤ K * L ∧ (L:ℝ) ≤ δ*t₀ ∧ L = firstLength

end Comparison.Depth
