import IsolatedRanks

/-! The recurrence for a subset of upper vertices and all their lower
neighbors. An additional relation on the upper vertices specifies the
required order. Invalid prefixes have weight zero. -/
namespace Study003.Orders.Delete
noncomputable section
open Classical Finset
variable {A : Type} [DecidableEq A]

structure Network (A : Type) where
  upper : Finset A
  lower : A → Finset A
  separate : ∀ v ∈ upper, ∀ a ∈ lower v, a ∉ upper

namespace Network
variable (G : Network A) (T : A → A → Prop) {S : Finset A} {v : A}

def vertices (S : Finset A) := S ∪ S.biUnion G.lower
def edge (a b : A) := b ∈ G.upper ∧ a ∈ G.lower b
def relation (a b : A) := G.edge a b ∨ T a b
def closedSet (S : Finset A) := ∀ b ∈ S, ∀ a, T a b → a ∈ S
def upperOrder := ∀ a b, T a b → a ∈ G.upper ∧ b ∈ G.upper ∧ a ≠ b

def weight (S : Finset A) :=
  if closedSet T S then count (G.relation T) (G.vertices S) else 0

def size (S : Finset A) := (G.vertices S).card

theorem included : S ⊆ G.vertices S := subset_union_left

theorem upper_iff (hs : S ⊆ G.upper) (hv : v ∈ G.upper) :
    v ∈ G.vertices S ↔ v ∈ S := by
  refine ⟨fun h => ?_,fun h => G.included h⟩
  rcases mem_union.mp h with h|h
  · exact h
  · obtain ⟨b,hb,e⟩ := mem_biUnion.mp h
    exact False.elim (G.separate _ (hs hb) _ e hv)

theorem shrink (hs : S ⊆ G.upper) (hv : v ∈ S) :
    G.vertices (S.erase v) ⊆ (G.vertices S).erase v := by
  intro a ha
  have ne : a ≠ v := by
    rintro rfl
    exact not_mem_erase _ _ ((G.upper_iff ((erase_subset _ _).trans hs) (hs hv)).mp ha)
  refine mem_erase.mpr ⟨ne,?_⟩
  rcases mem_union.mp ha with h|h
  · exact G.included (mem_of_mem_erase h)
  · obtain ⟨b,hb,e⟩ := mem_biUnion.mp h
    exact mem_union_right _ (mem_biUnion.mpr ⟨b,mem_of_mem_erase hb,e⟩)

theorem stripped (ht : G.upperOrder T) (hs : S ⊆ G.upper) (hv : v ∈ S) :
    count (G.relation T) ((G.vertices S).erase v) =
      count (G.relation T) (G.vertices (S.erase v)) *
        ((G.size S-1).factorial / (G.size (S.erase v)).factorial) := by
  unfold size
  rw [← card_erase_of_mem (G.included hv)]
  apply isolated _ (G.shrink hs hv)
  intro a ha hn b hb
  have rest (c : A) (hc : c ∈ (G.vertices S).erase v) (u : c ∈ G.upper) :
      c ∈ S.erase v := by
    obtain ⟨ne,h⟩ := mem_erase.mp hc
    exact mem_erase.mpr ⟨ne,(G.upper_iff hs u).mp h⟩
  have lo : a ∉ G.upper := fun h => hn (G.included (rest a ha h))
  constructor
  · rintro (e|e)
    · exact hn (mem_union_right _ (mem_biUnion.mpr ⟨b,rest b hb e.1,e.2⟩))
    · exact lo (ht _ _ e).1
  · rintro (e|e)
    · exact lo e.1
    · exact lo (ht _ _ e).2.1

theorem contribution (ht : G.upperOrder T) (hs : S ⊆ G.upper)
    (ok : closedSet T S) (hv : v ∈ S) :
    ending (G.relation T) (G.vertices S) v =
    G.weight T (S.erase v) * ((G.size S-1).factorial / (G.size (S.erase v)).factorial) := by
  by_cases h : closedSet T (S.erase v)
  · have out : ∀ a ∈ G.vertices S, ¬ G.relation T v a := by
      rintro a ha (e|e)
      · exact G.separate _ e.1 _ e.2 (hs hv)
      · have d := ht _ _ e
        have u := mem_erase.mpr ⟨Ne.symm d.2.2,(G.upper_iff hs d.2.1).mp ha⟩
        exact not_mem_erase _ _ (h a u v e)
    rw [ending_max _ (G.included hv) out,G.stripped T ht hs hv,weight,if_pos h]
  · unfold closedSet at h
    push_neg at h
    obtain ⟨b,hb,a,e,ha⟩ := h
    have mem := mem_of_mem_erase hb
    have eq : a = v := by
      by_contra ne
      exact ha (mem_erase.mpr ⟨ne,ok b mem a e⟩)
    subst a
    have bad : ¬ closedSet T (S.erase v) := fun g => ha (g b hb _ e)
    rw [ending_zero (G.relation T) (G.included mem) (Or.inr e),weight,if_neg bad,zero_mul]

theorem recurrence (ht : G.upperOrder T) (hs : S ⊆ G.upper)
    (ne : S.Nonempty) (ok : closedSet T S) :
    G.weight T S = ∑ v ∈ S, G.weight T (S.erase v) *
      ((G.size S-1).factorial / (G.size (S.erase v)).factorial) := by
  rw [weight,if_pos ok,partition_last _ (ne.mono G.included)]
  rw [← sum_subset G.included (f:=ending (G.relation T) (G.vertices S)) (by
    intro a ha hn
    obtain ⟨b,hb,h⟩ := mem_biUnion.mp ((mem_union.mp ha).resolve_left hn)
    exact ending_zero _ (G.included hb) (Or.inl ⟨hs hb,h⟩))]
  exact sum_congr rfl fun v hv => G.contribution T ht hs ok hv

theorem empty : G.weight T ∅ = 1 := by
  have H : closedSet T ∅ := by simp [closedSet]
  rw [weight,if_pos H]
  have E : G.vertices ∅ = ∅ := by ext; simp [vertices]
  rw [E,count,card_empty]
  let e : (↥(∅ : Finset A)) ≃ Fin 0 := Equiv.equivOfIsEmpty _ _
  apply Fintype.card_eq_one_iff.mpr
  refine ⟨⟨e,fun i => isEmptyElim i⟩,fun a => ?_⟩
  exact Subtype.ext (Equiv.ext fun i => isEmptyElim i)

/-- Any table satisfying these three rules computes the extension count. -/
theorem unique (ht : G.upperOrder T) (f : Finset A → ℕ)
    (base : f ∅ = 1) (zero : ∀ s ⊆ G.upper, ¬ closedSet T s → f s = 0)
    (step : ∀ s ⊆ G.upper, s.Nonempty → closedSet T s →
      f s = ∑ v ∈ s, f (s.erase v) * ((G.size s-1).factorial / (G.size (s.erase v)).factorial))
    (hs : S ⊆ G.upper) : f S = G.weight T S := by
  induction S using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · rw [h,base,G.empty]
    by_cases ok : closedSet T s
    · rw [step s hs h ok,G.recurrence T ht hs h ok]
      exact sum_congr rfl fun v hv => congrArg (· * _) (ih _ (erase_ssubset hv)
        ((erase_subset _ _).trans hs))
    · rw [zero s hs ok,weight,if_neg ok]

end Network
end
end Study003.Orders.Delete
