import MatchSupply
import SparseSupply

/-! The matching theorem and gap corollary, with no external hypotheses. -/
namespace Comparison.Matching
open Filter

theorem supply_verified : SparseInput := by
  intro b hb α ha
  obtain ⟨z,hz,hz',hh⟩ := Sparse.supply b hb α ha
  refine ⟨z,hz,hz',?_⟩
  filter_upwards [hh] with N hN
  intro V B _ _ _ _ _ hv hb
  exact hN V B hv hb

theorem matching : TriangleMatching :=
  matching_from_supply (all_supply supply_verified)

theorem gap {γ η : ℝ} (hg : 0 < γ) (hg' : γ < 1) (he : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ {s : ℕ} (C : Circuit (Fin n × Fin n) s),
      Separates γ C → (2:ℝ)^((n:ℝ)^(1-η)) ≤ s :=
  gap_from_triangle matching hg hg' he

end Comparison.Matching
