import Question

/-!
A gate list is written in reverse topological order, with the most
recent wire first. Wire names are the expressions they compute. Arguments
to unary and binary gates must be inputs, constants or earlier wires.
Duplicated gates and unused wires are allowed. A network may reuse any
wire, and a wire name may occur as both arguments of the same gate.
-/
namespace Hazard.Network
noncomputable section
open Classical Finset
variable {I : Type}

abbrev Board (I : Type) := List (Circuit I)
def live (s : Board I) (x : Circuit I) : Prop := x.internal = true → x ∈ s

def ready (s : Board I) : Circuit I → Prop
  | .con _ | .inp _ => False
  | .neg p => live s p
  | .gate _ p q => live s p ∧ live s q

def ordered : Board I → Prop
  | [] => True
  | x :: s => ready s x ∧ ordered s

def realizes (s : Board I) (c : Circuit I) := ordered s ∧ live s c

private theorem ready_of_mem (s : Board I) (hs : ordered s) {x : Circuit I}
    (hx : x ∈ s) : ready s x := by
  induction s with
  | nil => simp at hx
  | cons y s ih =>
    rw [ordered] at hs
    have old : ready s x := by
      rcases List.mem_cons.mp hx with rfl|h
      · exact hs.1
      · exact ih hs.2 h
    have up (p : Circuit I) (h : live s p) : live (y::s) p :=
      fun z => List.mem_cons_of_mem _ (h z)
    cases x with
    | con | inp => exact old
    | neg p => exact up p old
    | gate _ p q => exact ⟨up p old.1, up q old.2⟩

def needed (x : Circuit I) : Finset (Circuit I) :=
  x.nodes.filter (fun t => t.internal = true)

theorem covers {s : Board I} {x : Circuit I} (h : realizes s x) :
    needed x ⊆ s.toFinset := by
  induction x with
  | con | inp =>
    intro t ht
    simp only [needed, Circuit.nodes, mem_filter, mem_singleton] at ht
    rcases ht with ⟨rfl, z⟩
    contradiction
  | neg p ih =>
    have here := h.2 rfl
    have prev := ih ⟨h.1,ready_of_mem s h.1 here⟩
    simp only [needed, Circuit.nodes, filter_insert, Circuit.internal, if_true]
    exact insert_subset (List.mem_toFinset.mpr here) prev
  | gate _ p q ih jh =>
    have here := h.2 rfl
    have both := ready_of_mem s h.1 here
    simp only [needed, Circuit.nodes, filter_insert, Circuit.internal, if_true, filter_union]
    apply insert_subset (List.mem_toFinset.mpr here)
    exact union_subset (ih ⟨h.1,both.1⟩) (jh ⟨h.1,both.2⟩)

theorem gates_le {s : Board I} {x : Circuit I} (h : realizes s x) :
    x.gates ≤ s.length :=
  (card_le_card (covers h)).trans (List.toFinset_card_le _)

private theorem put (x : Circuit I) (s : Board I) (hs : ordered s) (nd : s.Nodup)
    (r : ready s x) :
    ∃ t : Board I, realizes t x ∧ t.Nodup ∧ t.toFinset = insert x s.toFinset := by
  by_cases hx : x ∈ s
  · exact ⟨s,⟨hs, fun _ => hx⟩, nd, (insert_eq_of_mem (List.mem_toFinset.mpr hx)).symm⟩
  · exact ⟨x::s,⟨⟨r, hs⟩,fun _ => List.mem_cons_self⟩, List.nodup_cons.mpr ⟨hx,nd⟩,
      List.toFinset_cons⟩

private theorem build (x : Circuit I) (s : Board I) (hs : ordered s) (nd : s.Nodup) :
    ∃ t : Board I, realizes t x ∧ t.Nodup ∧ t.toFinset = s.toFinset ∪ needed x := by
  induction x generalizing s with
  | con | inp =>
    refine ⟨s, ⟨hs, by simp [live,Circuit.internal]⟩, nd, ?_⟩
    ext z
    simp only [mem_union,needed,mem_filter,Circuit.nodes,mem_singleton]
    exact ⟨Or.inl,by rintro (h|⟨rfl,h⟩); exact h; contradiction⟩
  | neg p ih =>
    obtain ⟨t,ht,nt,et⟩ := ih s hs nd
    obtain ⟨v,hv,nv,ev⟩ := put (.neg p) t ht.1 nt ht.2
    refine ⟨v,hv,nv,?_⟩
    rw [ev,et]
    ext z
    simp only [needed,Circuit.nodes,filter_insert,Circuit.internal, if_true,mem_insert,mem_union]
    tauto
  | gate b p q ih jh =>
    obtain ⟨t,ht,nt,et⟩ := ih s hs nd
    obtain ⟨u,hu,nu,eu⟩ := jh t ht.1 nt
    have hp : live u p := by
      intro hx
      rw [← List.mem_toFinset,eu]
      exact mem_union_left _ (List.mem_toFinset.mpr (ht.2 hx))
    obtain ⟨v,hv,nv,ev⟩ := put (.gate b p q) u hu.1 nu ⟨hp,hu.2⟩
    refine ⟨v,hv,nv,?_⟩
    rw [ev,eu,et]
    ext z
    simp only [needed,Circuit.nodes,filter_insert,Circuit.internal,if_true,filter_union,
      mem_insert,mem_union]
    tauto

theorem exact_size (x : Circuit I) :
    ∃ t : Board I, realizes t x ∧ t.length = x.gates := by
  obtain ⟨t,h,n,e⟩ := build x [] trivial (by simp)
  refine ⟨t,h,?_⟩
  rw [← List.toFinset_card_of_nodup n,e]
  simp [needed,Circuit.gates]

variable [Fintype I]

theorem minimum (f : (I → Bool) → Bool) :
    (∃ (s : Board I) (x : Circuit I), realizes s x ∧ x.eval = f ∧ s.length = L f) ∧
    ∀ (s : Board I) (x : Circuit I), realizes s x → x.eval = f → L f ≤ s.length := by
  constructor
  · obtain ⟨x,hx,cost⟩ := Nat.find_spec (has_cost f)
    obtain ⟨s,h,e⟩ := exact_size x
    exact ⟨s,x,h,hx,e.trans cost⟩
  · rintro s x h rfl
    exact (L_le x).trans (gates_le h)

theorem network_bound :
    ∃ φ : ℕ → ℕ, ∀ (n k : ℕ) (f : (Fin n → Bool) → Bool),
      ∃ (s : Board (Fin n)) (c : Circuit (Fin n)), realizes s c ∧
        s.length ≤ φ k * (L f + n + 3) * (n + 1)^2 ∧ Safe k f c := by
  obtain ⟨φ,h⟩ := journal_question
  refine ⟨φ, fun n k f => ?_⟩
  obtain ⟨c,b,safe⟩ := h n k f
  obtain ⟨s,hs,cost⟩ := exact_size c
  exact ⟨s,c,hs,cost.le.trans (c.gates_le.trans b),safe⟩

#print axioms minimum
#print axioms network_bound
end
end Hazard.Network
