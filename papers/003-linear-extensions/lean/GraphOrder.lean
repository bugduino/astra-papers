import Addresses

/-!
The three orders in Theorem 1. This file packages graph properties for
the same strict relations used by Orders.Ext, including the version
where a leaf is a new element of an Option type.
-/
namespace Study003.Graph
noncomputable section
open Classical Relation
open Study003.Orders
variable {α β L V : Type}

/-- Degree in the undirected graph of strict relations. When there is no
three-element chain every strict relation is a cover. -/
def degree [Fintype α] (R : α → α → Prop) (x : α) : ℕ :=
  (Finset.univ.filter (fun y => R x y ∨ R y x)).card

structure HeightTwo [Fintype α] (R : α → α → Prop) : Prop where
  irrefl : Irreflexive R
  trans : Transitive R
  edge : ∃ x y, R x y
  noThree : ∀ x y z, ¬ (R x y ∧ R y z)
  connected : ∀ x y, EqvGen R x y
  maximum : ∀ x, degree R x ≤ 82
  lower : ∀ x y, R x y → degree R x ≤ 4

theorem strict_cover [Fintype α] {R : α → α → Prop} (h : HeightTwo R) (x y : α) :
    R x y ↔ R x y ∧ ¬∃ z, R x z ∧ R z y := by
  exact ⟨fun he => ⟨he, fun ⟨z,hz⟩ => h.noThree x z y hz⟩, And.left⟩

theorem level_degrees [Fintype L] [Fintype V] (E : L → V → Prop) :
    (∀ a, degree (twoLevels E) (.inl a) = (Finset.univ.filter (E a)).card) ∧
    (∀ b, degree (twoLevels E) (.inr b) = (Finset.univ.filter (fun a => E a b)).card) := by
  constructor <;> intro i <;>
    rw [degree, Finset.card_filter, Fintype.sum_sum_type, Finset.card_filter] <;> simp [twoLevels]

theorem of_levels [Fintype L] [Fintype V] (E : L → V → Prop)
    (he : ∃ x y, twoLevels E x y)
    (hc : ∀ x y, EqvGen (twoLevels E) x y)
    (hl : ∀ a, (Finset.univ.filter (E a)).card ≤ 4)
    (hu : ∀ b, (Finset.univ.filter (fun a => E a b)).card ≤ 82) :
    HeightTwo (twoLevels E) := by
  obtain ⟨dl,du⟩ := level_degrees E
  refine ⟨fun x h => no_three E x x x ⟨h,h⟩, fun {_ _ _} h h' =>
    False.elim (no_three E _ _ _ ⟨h,h'⟩), he, no_three E, hc, ?_, ?_⟩
  · rintro (a|b)
    · rw [dl]
      exact (hl a).trans (by decide)
    · rw [du]
      exact hu b
  · rintro (a|b) y hy
    · rw [dl]
      exact hl a
    · cases y <;> exact False.elim hy

theorem connected_map {R : α → α → Prop} {Q : β → β → Prop} (f : α → β)
    (h : ∀ a b, R a b → Q (f a) (f b)) {x y : α} (e : EqvGen R x y) :
    EqvGen Q (f x) (f y) := by
  induction e with
  | rel a b hab => exact .rel _ _ (h a b hab)
  | refl a => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

theorem transfer_shape [Fintype α] [Fintype β] {R : α → α → Prop} {Q : β → β → Prop}
    (e : α ≃ β) (h : ∀ x y, R x y ↔ Q (e x) (e y)) (hr : HeightTwo R) :
    HeightTwo Q := by
  have hd (x : α) : degree R x = degree Q (e x) := by
    rw [degree,degree, Finset.card_filter, Finset.card_filter]
    refine Fintype.sum_equiv e _ _ ?_
    intro y
    simp only [h]
  obtain ⟨a,b,hab⟩ := hr.edge
  have h₃ : ∀ x y z, ¬(Q x y ∧ Q y z) := by
    intro x y z
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,rfl⟩ := e.surjective y
    obtain ⟨z,rfl⟩ := e.surjective z
    rw [← h, ← h]
    exact hr.noThree x y z
  refine ⟨fun x he => h₃ x x x ⟨he,he⟩,fun {_ _ _} h₁ h₂ =>
    False.elim (h₃ _ _ _ ⟨h₁,h₂⟩),⟨e a,e b,(h a b).mp hab⟩,h₃,?_,?_,?_⟩
  · intro x y
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,rfl⟩ := e.surjective y
    exact connected_map e (fun x y => (h x y).mp) (hr.connected x y)
  · intro x
    obtain ⟨x,rfl⟩ := e.surjective x
    rw [← hd]
    exact hr.maximum x
  · intro x y
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,rfl⟩ := e.surjective y
    rw [← hd,← h]
    exact hr.lower x y

theorem leaf_connected {R : α → α → Prop} (p : α) (h : ∀ x y, EqvGen R x y) :
    ∀ x y, EqvGen (leaf R p) x y := by
  have hs : ∀ x, EqvGen (leaf R p) (some p) x := by
    rintro (_|x)
    · exact .symm _ _ (.rel none (some p) rfl)
    · exact connected_map some (fun _ _ h' => h') (h p x)
  exact fun x y => .trans _ _ _ (.symm _ _ (hs x)) (hs y)

theorem augmented_connected (E : L → V → Prop) (p : V)
    (h : ∀ x y, EqvGen (twoLevels E) x y) :
    ∀ x y, EqvGen (twoLevels (augmented E p)) x y := by
  intro x y
  let e : Option L ⊕ V ≃ Option (L ⊕ V) := moveLeaf
  have he (a b : Option (L ⊕ V)) :
      leaf (twoLevels E) (.inr p) a b → twoLevels (augmented E p) (e.symm a) (e.symm b) := by
    rw [move_preserves]
    simp [e]
  simpa only [Equiv.symm_apply_apply] using
    connected_map e.symm he (leaf_connected (.inr p) h (e x) (e y))

namespace Alloc

open Study003.Compiler
variable {ι : Type} {bs : List (Link.Block ι)}

abbrev Vertex (bs : List (Link.Block ι)) (s : ι) :=
  Fin (graph bs s).length ⊕ U bs

def Q (bs : List (Link.Block ι)) (s : ι) : Vertex bs s → Vertex bs s → Prop :=
  twoLevels (Rel (graph bs s))

def p (bs : List (Link.Block ι)) (s : ι) (b : Bool) : Vertex bs s := .inr (Z bs b)

theorem distinguished (bs : List (Link.Block ι)) (s : ι) :
    p bs s false ≠ p bs s true ∧ ∀ b x, ¬Q bs s (p bs s b) x := by
  refine ⟨fun he => endpoints_ne bs (Sum.inr.inj he), ?_⟩
  rintro b (a|u) <;> exact id

theorem common_order [Fintype ι] (hn : Normal bs) (s : ι) : HeightTwo (Q bs s) :=
  of_levels _ (height bs s).1 (connected hn s) (lower bs s) (upper hn s)

theorem leaf_order [Fintype ι] (hn : Normal bs) (s : ι) (b : Bool) :
    HeightTwo (leaf (Q bs s) (p bs s b)) := by
  apply transfer_shape moveLeaf (move_preserves (Rel (graph bs s)) (Z bs b))
  exact of_levels _ ⟨.inl none,.inr (Z bs b),rfl⟩
    (augmented_connected _ _ (connected hn s)) (augmented_lower bs s b) (augmented_upper hn s b)

theorem three_orders [Fintype ι] (hn : Normal bs) (s : ι) :
    HeightTwo (Q bs s) ∧
      (∀ b, HeightTwo (leaf (Q bs s) (p bs s b))) ∧
      p bs s false ≠ p bs s true ∧ (∀ b x, ¬Q bs s (p bs s b) x) ∧
      Fintype.card (Vertex bs s) ≤ 25 + 770 * bs.length :=
  ⟨common_order hn s,leaf_order hn s,(distinguished bs s).1,(distinguished bs s).2,size hn s⟩

/-- Linear bounds for the actual lists emitted by the construction.
Counting the lengths of the raw lists also counts any redundant mentions. -/
theorem emitted_size (bs : List (Link.Block ι)) (s : ι) :
    (graph bs s).length ≤ 5 + 154 * bs.length ∧
    (graph bs s).flatten.length ≤ 20 + 616 * bs.length := by
  have hn := size_bound (S bs) (T bs) s (P bs) (Z bs) (jobs bs)
  rw [jobs_length] at hn
  change (graph bs s).length ≤ 5 + 154 * bs.length at hn
  have h (rs : Rows (U bs)) (hs : Short rs) : rs.flatten.length ≤ 4 * rs.length := by
    induction rs with
    | nil => simp
    | cons xs rs ih =>
      obtain ⟨hx,hr⟩ := List.forall_mem_cons.mp hs
      rw [List.flatten_cons,List.length_append,List.length_cons]
      have ht := ih hr
      omega
  have he := h _ (short bs s)
  exact ⟨hn,by omega⟩

theorem schedule_size (bs : List (Link.Block ι)) :
    aCount bs ≤ 4 * bs.length ∧ pCount bs ≤ 18 * bs.length ∧
      (commands bs).length ≤ 7 * bs.length := by
  have h : aCount bs ≤ 4 * bs.length ∧ pCount bs ≤ 18 * bs.length ∧
      pCount bs ≤ 14 * bs.length + aCount bs := by
    induction bs with
    | nil => simp [aCount,pCount]
    | cons b bs ih =>
      obtain ⟨r,q,row⟩ := b
      cases row <;>
        simp only [aCount,pCount,List.map_cons,List.sum_cons,List.length_cons,
          auxLen,pathLen] at ih ⊢ <;> omega
  have ha := commands_aux bs
  have hp := commands_path bs
  exact ⟨h.1,h.2.1,by omega⟩

/-- An added leaf creates one vertex and exactly one edge. -/
theorem augmented_size [Fintype ι] (hn : Normal bs) (s : ι) :
    Fintype.card (Option (Vertex bs s)) ≤ 26 + 770 * bs.length ∧
    (graph bs s).flatten.length + 1 ≤ 21 + 616 * bs.length := by
  rw [Fintype.card_option]
  have hv : Fintype.card (Vertex bs s) ≤ 25 + 770 * bs.length := size hn s
  have he := (emitted_size bs s).2
  omega

#print axioms Study003.Graph.Alloc.emitted_size
#print axioms Study003.Graph.Alloc.schedule_size
#print axioms Study003.Graph.Alloc.augmented_size
#print axioms Study003.Graph.Alloc.three_orders

end Alloc
end
end Study003.Graph
