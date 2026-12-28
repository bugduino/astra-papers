import FragMixedColor

/-! The decoder depends only on the fresh enlarged sample and the colors.
Minimality recovers the missed subfamily even though the decoded member
need not be the planted member. -/
noncomputable section
namespace Frag.Mixed
open Finset
open scoped Classical
variable {V : Type*} [DecidableEq V] {K j : ℕ} {D z y : Parts V}
    {χ : V → Color K} {Z U : Finset V}

def missed (z : Parts V) (Z : Finset V) := z.filter (fun e => Disjoint e Z)

lemma missed_sub (z : Parts V) (Z : Finset V) : missed z Z ⊆ z := filter_subset _ _

lemma missed_disj (z : Parts V) (Z : Finset V) : Disjoint (verts (missed z Z)) Z := by
  refine disjoint_left.mpr ?_
  intro v hv hZ
  obtain ⟨e,he,hv⟩ := mem_biUnion.mp hv
  exact disjoint_left.mp (mem_filter.mp he).2 hv hZ

lemma recover_Z (z : Parts V) (Z : Finset V) :
    (Z ∪ verts (missed z Z)) \ verts (missed z Z) = Z := by
  have hd := (missed_disj z Z).symm
  ext v
  simp only [mem_sdiff,mem_union]
  exact ⟨fun h => h.1.resolve_right h.2, fun h => ⟨Or.inl h,disjoint_left.mp hd h⟩⟩

def Legal (χ : V → Color K) (U : Finset V) (y : Parts V) :=
  ∀ e ∈ y, ((∀ v ∈ e, χ v = none) ∧ ¬ Disjoint e U) ∨
    (e ⊆ U ∧ ∃ c : Option (Fin (2*K)), (c = none ↔ e.card = 1) ∧ ∀ v ∈ e, χ v = some c)

lemma legal_self (hz : Valid z) (h : Encoded K z (missed z Z) χ) :
    Legal χ (Z ∪ verts (missed z Z)) z := by
  obtain ⟨σ,hσ⟩ := h
  intro e he
  by_cases hh : e ∈ missed z Z
  · right
    refine ⟨fun v hv => mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨e,hh,hv⟩)),?_⟩
    rcases hz.size e he with hs|hs
    · exact ⟨none,by simp [hs],fun v hv => by rw [hσ e he v hv]; simp [code,pairs,hh,hs]⟩
    · have hp : e ∈ pairs (missed z Z) := mem_filter.mpr ⟨hh,hs⟩
      exact ⟨some (σ ⟨e,hp⟩),by simp [hs],fun v hv => by rw [hσ e he v hv]; simp [code,hp]⟩
  · left
    refine ⟨fun v hv => ?_,fun hd => hh (mem_filter.mpr ⟨he,hd.mono_right subset_union_left⟩)⟩
    rw [hσ e he v hv]
    simp [code,pairs,hh]

lemma code_some {σ : Codes K D} {e : Finset V} (he : e ∈ D) :
    code D σ e ≠ none := by unfold code; split <;> simp [he]

lemma code_single {σ : Codes K D} {e : Finset V} (h : Valid D)
    (he : e ∈ D) (hc : code D σ e = some none) : e.card = 1 := by
  rcases h.size e he with hs|hs
  · exact hs
  · simp [code,pairs,he,hs] at hc

lemma code_pair {σ : Codes K D} {e : Finset V} {i : Fin (2*K)}
    (hc : code D σ e = some (some i)) : ∃ h : e ∈ pairs D, σ ⟨e,h⟩ = i := by
  unfold code at hc
  split at hc
  · exact ⟨by assumption, by simpa using hc⟩
  · split at hc <;> simp at hc

lemma recover_missed (hz : Valid z) (hy : Valid y)
    (hh : Encoded K z (missed z Z) χ) (h : Legal χ (Z ∪ verts (missed z Z)) y) :
    missed y Z ⊆ missed z Z := by
  obtain ⟨σ,hσ⟩ := hh
  intro e he
  obtain ⟨hey,hed⟩ := mem_filter.mp he
  rcases h e hey with ⟨hcol,hmeet⟩|⟨hsub,c,hc,hcol⟩
  · obtain ⟨v,hv,hvu⟩ := not_disjoint_iff.mp hmeet
    have ha := (mem_union.mp hvu).resolve_left (disjoint_left.mp hed hv)
    obtain ⟨a,ha,hva⟩ := mem_biUnion.mp ha
    exact (code_some (σ := σ) ha
      ((hσ a (missed_sub _ _ ha) v hva).symm.trans (hcol v hv))).elim
  have hh (v : V) (hv : v ∈ e) : ∃ d ∈ missed z Z, v ∈ d ∧ code (missed z Z) σ d = some c := by
    have ha := (mem_union.mp (hsub hv)).resolve_left (disjoint_left.mp hed hv)
    obtain ⟨a,ha,hva⟩ := mem_biUnion.mp ha
    exact ⟨a,ha,hva,(hσ a (missed_sub _ _ ha) v hva).symm.trans (hcol v hv)⟩
  obtain ⟨v,hv⟩ := hy.ne hey
  obtain ⟨d,hd,hvd,hdc⟩ := hh v hv
  have hdz := hz.sub (missed_sub z Z)
  have heq : e = d := by
    cases c with
    | none =>
      have he1 := hc.mp rfl
      have hd1 := code_single hdz hd hdc
      obtain ⟨a,rfl⟩ := card_eq_one.mp he1
      obtain ⟨b,rfl⟩ := card_eq_one.mp hd1
      simp only [mem_singleton] at hv hvd
      rw [← hv,← hvd]
    | some i =>
      obtain ⟨hd',hi⟩ := code_pair hdc
      refine eq_of_subset_of_card_le ?_ ?_
      · intro w hw
        obtain ⟨d',_,hwd',he'⟩ := hh w hw
        obtain ⟨hd'',hi'⟩ := code_pair he'
        have hd'e : d' = d := congrArg Subtype.val (σ.injective (hi'.trans hi.symm))
        exact hd'e ▸ hwd'
      · have hh := hy.size e hey
        have hne := mt hc.mpr (by simp)
        rw [(mem_filter.mp hd').2,hh.resolve_left hne]
  exact heq.symm ▸ hd

end Frag.Mixed
