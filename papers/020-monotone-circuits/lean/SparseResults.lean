import SparseBadBlocks
import SparseMain
import SparseIndex

/-! Theorem 5.1 as bounds on the two actual suprema. This module also
imports the sparse-subset theorem and the polynomial-width corollary. -/
noncomputable section
namespace Sparse
open Filter Finset
variable {α z ε : ℝ} {w : ℕ}

abbrev Instance (V : Type) [Fintype V] [DecidableEq V] :=
  Comparison.Law (V → Bool) × (Finset V → ℝ)

def eligible {V : Type} [Fintype V] [DecidableEq V] (z R : ℝ) (i : Instance V) :=
  Comparison.Pattern z⁻¹ i.1 ∅ ∧ Frag.Spread R i.2 ∧ ∑ U, i.2 U = 1

def missing {V : Type} [Fintype V] [DecidableEq V] (i : Instance V) :=
  Frag.mass i.2 (fun U => ¬ Frag.Shatter (fun y => 0 < i.1.wt y) ∅ U)

def rare {V : Type} [Fintype V] [DecidableEq V] (N : ℕ) (i : Instance V) :=
  Frag.mass i.2 (fun U => ¬ Ample N i.1 U)

theorem sharp_shattering (hz : 1/2 < z) (h1 : z < 1) (hw : 0 < w)
    (hgeo : 1 ≤ geo z w) (hmin : ∀ j < w, geo z j < 1)
    (ha : 0 < α) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = N →
      let S := {i : Instance V | eligible z ((N:ℝ)^α) i}
      let x := min 0 (1-α*w)
      ((N:ℝ)^x/(2*w) ≤ sSup (missing '' S) ∧ sSup (missing '' S) ≤ (N:ℝ)^(x+ε)) ∧
      ((N:ℝ)^x/(2*w) ≤ sSup (rare N '' S) ∧ sSup (rare N '' S) ≤ (N:ℝ)^(x+ε)) := by
  filter_upwards [shatter_upper hz h1 hw hgeo hmin ha he,
    eventually_ge_atTop (2*w)] with N hu hn
  intro V _ _ hV S x
  have hh (i : Instance V) (hi : eligible z ((N:ℝ)^α) i) :=
    hu V hV.le _ le_rfl i.2 hi.2.1 i.1 hi.1
  have hl := shatter_lower hz h1 hw hgeo ha (show 2*w ≤ Fintype.card V by omega)
  rw [hV] at hl
  obtain ⟨P,μ,hp,hμ,ht,hb,hb'⟩ := hl
  have hi : eligible z ((N:ℝ)^α) (V:=V) (P,μ) := ⟨hp,hμ,ht⟩
  exact ⟨sandwich (fun i h => (hh i h).1.trans (hh i h).2) ⟨(P,μ),hi,hb⟩,
    sandwich (fun i h => (hh i h).2) ⟨(P,μ),hi,hb.trans hb'⟩⟩

end Sparse
