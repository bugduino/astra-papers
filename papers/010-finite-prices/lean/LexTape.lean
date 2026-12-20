import LexSigns
namespace Astra.Finite.Lex
noncomputable section
open Classical Finset Submodule
variable {I : Type} [Fintype I] {d : ℕ} {a b : V I} {q r : List (V I)}
abbrev Angles (I : Type) := List (V I) → V I
abbrev Ledger (I : Type) := Tape I (List (V I))
variable {l : Ledger I} {f g : Fn I} {u v : Angles I}

def Near (f : Fn I) (u : Angles I) :=
  ∀ q, ∃ S : Finset (V I), ∀ p : V I, (∀ a ∈ S, plus q a ↔ 0 < form a p) →
    f p = form (u q) p

lemma Near.base (a : V I) : Near (form a) (fun _ => a) := fun _ => ⟨∅,fun _ _ => rfl⟩

lemma Near.add (h : Near f u) (k : Near g v) : Near (f+g) (u+v) := by
  intro q
  obtain ⟨A,ha⟩ := h q
  obtain ⟨B,hb⟩ := k q
  refine ⟨A∪B,fun p good => ?_⟩
  rw [Pi.add_apply,ha p (fun x hx => good x (mem_union_left _ hx)),
    hb p (fun x hx => good x (mem_union_right _ hx))]
  simp [form,add_mul,sum_add_distrib]

lemma Near.scale (h : Near f u) (c : ℝ) : Near (c • f) (c • u) := by
  intro q
  obtain ⟨A,ha⟩ := h q
  refine ⟨A,fun p good => ?_⟩
  rw [Pi.smul_apply,ha p good]
  simp [form,mul_sum,mul_assoc]

def test (u : Angles I) : Gate I (List (V I)) where
  u := u
  z q := if plus q (u q) then u q else 0
  branch _ := by split <;> simp

lemma Near.gate (h : Near f u) : Near (rect f) (test u).z := by
  intro q
  obtain ⟨A,ha⟩ := h q
  refine ⟨insert (u q) A,fun p good => ?_⟩
  rw [rect,ha p (fun x hx => good x (mem_insert_of_mem hx))]
  simp only [test,good _ (mem_insert_self _ _)]
  split
  · exact max_eq_right (by linarith)
  · rw [max_eq_left (by linarith)]; simp [form]

def Legal (l : Ledger I) := Ordered l ∧ ∀ t ∈ l, t = test t.u
def Handles (l : Ledger I) (S : Reg I) :=
  ∀ f ∈ S, ∃ u, Wire l u ∧ Near f u

variable {S T : Reg I}
lemma Handles.read (h : Handles l S) (hf : Ready ⊤ S f) :
    ∃ u, Wire l u ∧ Near f u := by
  obtain ⟨w,_,x,hx,rfl⟩ := hf
  obtain ⟨u,hu,he⟩ := h x hx
  exact ⟨_,.add (.fixed w) hu,(Near.base w).add he⟩

lemma Handles.more (h : Handles l S) (hf : Near f u) :
    Handles (l++[test u]) (store S f) := by
  intro v hv
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_sup.mp hv
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp hy
  obtain ⟨w,hw,he⟩ := h x hx
  exact ⟨_,.add (hw.weaken (fun a ha => List.mem_append_left _ ha))
    (.scale c (.read (by simp : test u ∈ l++[test u]))),he.add (hf.gate.scale c)⟩

lemma build {p : List (Fn I)} (h : Run ⊤ S p T) (ok : Legal l) (hu : Handles l S) :
    ∃ r, Legal r ∧ Handles r T ∧ r.length = l.length + p.length := by
  induction h generalizing l with
  | nil => exact ⟨l,ok,hu,rfl⟩
  | @step _ f _ _ hf _ ih =>
    obtain ⟨u,w,z⟩ := hu.read hf
    have le : Legal (l++[test u]) := by
      refine ⟨ok.1.next w,fun t ht => ?_⟩
      rcases List.mem_append.mp ht with h|h
      · exact ok.2 t h
      · rw [List.mem_singleton.mp h]; rfl
    obtain ⟨r,k,e,s⟩ := ih le (hu.more z)
    refine ⟨_,k,e,?_⟩
    simp at s ⊢; omega

lemma issue {p : List (Fn I)} (h : Network p f) :
    ∃ l : Ledger I, Legal l ∧ l.length = p.length ∧ ∃ u, Wire l u ∧ Near f u := by
  obtain ⟨T,ht,hr⟩ := h
  have ha : Handles ([] : Ledger I) ⊥ := by
    intro g hg
    rw [mem_bot] at hg
    exact ⟨_,.fixed 0,fun _ => ⟨∅,fun _ _ => by simp [hg,form]⟩⟩
  obtain ⟨l,e,hc,hlen⟩ := build ht ⟨.nil,by simp⟩ ha
  exact ⟨l,e,by simpa using hlen,hc.read hr⟩
#print axioms issue
end
end Astra.Finite.Lex
