import MatchingMain

/-! Corollary 9.2 with the two predicates on arbitrary bipartite graphs,
and its stronger test on permutation and cover graphs. -/
namespace Comparison.Matching
open Finset Filter Equiv
variable {n s : ℕ} {γ η : ℝ}

def Contains (x : Fin n × Fin n → Bool) (F : Finset (Fin n × Fin n)) :=
  DisjointEdges (bip n) F ∧ ∀ e ∈ F, x e = true

def SolvesGap (γ : ℝ) (C : Circuit (Fin n × Fin n) s) :=
  ∃ θ : ℝ, ∀ x : Fin n × Fin n → Bool,
    ((∃ F, Contains x F ∧ F.card = n) → θ < C.eval x) ∧
    ((∀ F, Contains x F → (F.card:ℝ) < γ*n) → C.eval x ≤ θ)

theorem SolvesGap.tests {C : Circuit (Fin n × Fin n) s} (h : SolvesGap γ C) :
    Separates γ C := by
  obtain ⟨θ,h⟩ := h
  intro σ T hT
  refine lt_of_le_of_lt ((h _).2 ?_) ((h _).1 ⟨permEdges σ,⟨disjoint_perm σ,
    fun _ he => decide_eq_true he⟩,?_⟩)
  · intro F hF
    have hh := matching_covered (bip n) F hF.1 T (fun e he => of_decide_eq_true (hF.2 e he))
    exact lt_of_le_of_lt (Nat.cast_le.mpr hh) hT
  · rw [permEdges,card_image_of_injective _ (fun _ _ he => congrArg Prod.fst he),
      card_univ,Fintype.card_fin]

theorem matching_gap (hg : 0 < γ) (hg' : γ < 1) (he : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ {s : ℕ} (C : Circuit (Fin n × Fin n) s),
      SolvesGap γ C → (2:ℝ)^((n:ℝ)^(1-η)) ≤ s := by
  filter_upwards [gap hg hg' he] with n hn s C h
  exact hn C h.tests
end Comparison.Matching
