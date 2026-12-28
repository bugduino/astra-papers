import SparseCore
import SparseGap
import SparseStep
/-! Combining core extraction with the degree gap. The tests in the
conclusion use fresh thinnings of the specified half-mask K. -/
noncomputable section
namespace Sparse
open Finset
variable {V : Type*} [Fintype V] [LinearOrder V]
  {p θ l σ τ N δ W : ℝ} {μ : Law (Finset V)} {u Q : ℕ}

namespace Tilt
variable (A : Tilt p μ)

theorem chosen_core (h : Rates θ l σ τ)
    (hc : CoreRates (2*l) (2*θ) (remain (2*θ) (l/θ)) N δ τ σ W u)
    (hn : Fintype.card V ≤ N) (K : Finset V) (v : V)
    (hv : v ∈ A.chosen θ l σ τ K) :
    ∃ T ⊆ K, T.card < u ∧
      thin (2*θ) K (fun x => A.b θ {v} (x ∪ T)) ≤ 2*σ := by
  let G := fun x => A.b θ {v} (K ∩ x)
  have hg (x) : 0 ≤ G x ∧ G x ≤ 1 := ⟨A.b_nn h.θpos h.θlt _ _,A.b_le h.θpos h.θlt _ _⟩
  let H := A.cheap θ l σ K v
  have hh (x) : 0 ≤ H x ∧ H x ≤ 1 := by unfold H cheap; split <;> norm_num
  have he (x) (hx : H x ≠ 0) : A.mean θ l K v x ≤ σ := by
    by_contra hn
    simp [H,cheap,hn] at hx
  obtain ⟨T,ht,hb⟩ := core hc hn G H hg hh (mem_filter.mp hv).2 he
  refine ⟨K ∩ T,inter_subset_left,lt_of_le_of_lt (card_le_card inter_subset_right) ht,?_⟩
  simpa only [thin,G,inter_union_distrib_left] using hb

structure Pack (θ l σ τ : ℝ) (u Q : ℕ) (K : Finset V) where
  T : Finset V
  J : Finset V
  core : V → Finset V
  sub : T ⊆ K
  sep : Separated J (fun v => (insert v (core v)) \ T)
  small : T.card * Q ≤ u^2*(u+1)*J.card
  many : (A.chosen θ l σ τ K).card ≤ u*(u+1)*Q^u*J.card
  outside : ∀ v ∈ J, v ∉ K
  whereCore : ∀ v ∈ J, core v ⊆ K
  short : ∀ v ∈ J, (core v).card < u
  score : ∀ v ∈ J, thin (2*θ) K (fun x => A.b θ {v} (x ∪ core v)) ≤ 2*σ

theorem pack_exists (h : Rates θ l σ τ)
    (hc : CoreRates (2*l) (2*θ) (remain (2*θ) (l/θ)) N δ τ σ W u)
    (hn : Fintype.card V ≤ N) (hq : 1 < Q) (K : Finset V) :
    Nonempty (A.Pack θ l σ τ u Q K) := by
  let M := A.chosen θ l σ τ K
  have hh (v : V) : ∃ T : Finset V, v ∈ M → T ⊆ K ∧ T.card < u ∧
      thin (2*θ) K (fun x => A.b θ {v} (x ∪ T)) ≤ 2*σ := by
    by_cases hv : v ∈ M
    · obtain ⟨T,hT⟩ := A.chosen_core h hc hn K v hv
      exact ⟨T,fun _ => hT⟩
    · exact ⟨∅,fun h => False.elim (hv h)⟩
  choose D hD using hh
  have hv (v) (h : v ∈ M) : v ∉ K := (mem_filter.mp (mem_filter.mp h).1).2.1
  obtain ⟨T,ht,J,hj,hs,hb,hm⟩ :=
    gapmatch (u:=u) hq M K (fun v => insert v (D v)) (fun v h =>
      ⟨hv _ h,mem_insert_self _ _,insert_subset_insert v (hD v h).1,
        (card_insert_le _ _).trans (hD v h).2.1⟩)
  exact ⟨⟨T,J,D,ht,hs,hb,hm,fun v h' => hv _ (hj h'),
    fun v h' => (hD v (hj h')).1,fun v h' => (hD v (hj h')).2.1,
    fun v h' => (hD v (hj h')).2.2⟩⟩

namespace Pack
variable {A} {K : Finset V} (D : A.Pack θ l σ τ u Q K)
def edge (v) := insert v (D.core v) \ D.T

theorem marked (v) (hv : v ∈ D.J) : v ∈ D.edge v :=
  mem_sdiff.mpr ⟨mem_insert_self _ _,fun h => D.outside v hv (D.sub h)⟩

theorem inj : Set.InjOn D.edge ↑D.J := by
  intro v hv w hw he
  by_contra hn
  exact disjoint_left.mp (D.sep v hv w hw hn) (D.marked v hv) (show v ∈ D.edge w from he ▸ D.marked v hv)

theorem matching (I : Finset V) (hi : I ⊆ D.J) : Matching u (I.image D.edge) := by
  constructor
  · intro E he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp he
    exact ⟨⟨v,D.marked v (hi hv)⟩,(card_le_card sdiff_subset).trans
      ((card_insert_le _ _).trans (D.short _ (hi hv)))⟩
  · intro E he F hf hne
    obtain ⟨v,hv,rfl⟩ := mem_image.mp he
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hf
    exact D.sep _ (hi hv) _ (hi hw) (fun h => hne (congrArg _ h))

end Pack
end Tilt
end Sparse
