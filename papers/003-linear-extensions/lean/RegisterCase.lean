import RegisterBox

namespace Study003.Register
open Sweep

abbrev Flag (X : Type) := Unit ⊕ X

def flagged (b : Bool) (x : Stacks X) : Stacks (Flag X) := cat (fun _ => [b]) x

namespace Box
variable {X Y I : Type} [Fintype Y]

def flagRead (v : Column (Flag Y ⊕ I)) := (v (.inl (.inl ()))).getD false

def deliver (f : Y → I) : Code (Flag Y ⊕ I) :=
  Code.atom fun _ => cat
    (cat (fun _ => .clear) (Edit.copy ∘ Sum.inr ∘ f))
    (Edit.copy ∘ Sum.inr)

omit [Fintype Y] in
theorem delivered (f : Y → I) (y : Stacks (Flag Y)) (a : Stacks I) :
    (deliver f).Runs (cat y a) 1 (cat (cat (fun _ => []) (a ∘ f)) a) := by
  let d : Flag Y ⊕ I → Edit (Flag Y ⊕ I) := cat
    (cat (fun _ => .clear) (Edit.copy ∘ Sum.inr ∘ f))
    (Edit.copy ∘ Sum.inr)
  have he : act (cat y a) d = cat (cat (fun _ => []) (a ∘ f)) a := by
    funext j
    rcases j with ((_ | _) | _) <;> rfl
  rw [← he]
  exact Code.single (fun _ => d) _

variable (p q : Box X Y)

def branch : Box (Flag X) Y where
  R := Flag Y ⊕ (p.R ⊕ q.R)
  fin := inferInstanceAs (Fintype (Flag Y ⊕ (p.R ⊕ q.R)))
  load := cat (cat (some ∘ Sum.inl) (fun _ => none))
    (cat (fun i => (p.load i).map Sum.inr) (fun j => (q.load j).map Sum.inr))
  port := Sum.inl ∘ Sum.inr
  code := Code.choose flagRead
    (((p.code.fst q.R).snd (Flag Y)).join (deliver (Sum.inl ∘ p.port)))
    (((q.code.snd p.R).snd (Flag Y)).join (deliver (Sum.inr ∘ q.port)))

def scratch (Y : Type) (b : Bool) : Stacks (Flag Y) := flagged b (fun _ => [])

theorem branch_init (x : Stacks X) (b : Bool) :
    (p.branch q).initial (flagged b x) =
      cat (scratch Y b) (cat (p.initial x) (q.initial x)) := by
  funext j
  rcases j with ((g | _) | (i | j))
  · rfl
  · rfl
  · change fromSlot (flagged b x) ((p.load i).map Sum.inr) = fromSlot x (p.load i)
    cases p.load i <;> rfl
  · change fromSlot (flagged b x) ((q.load j).map Sum.inr) = fromSlot x (q.load j)
    cases q.load j <;> rfl

variable {p q} {m : ℕ} {x : Stacks X} {y : Stacks Y}

theorem Runs.yes (q : Box X Y) (h : p.Runs x m y) :
    (p.branch q).Runs (flagged true x) (m+1+1) y := by
  obtain ⟨a,ha,rfl⟩ := h
  have H := ((ha.fst (q.initial x)).snd (scratch Y true)).seq
    (delivered (Sum.inl ∘ p.port) _ _)
  have B := Code.yes flagRead
    (((q.code.snd p.R).snd (Flag Y)).join (deliver (Sum.inr ∘ q.port))) rfl H
  unfold Runs
  rw [branch_init]
  exact ⟨_,B,rfl⟩

theorem Runs.no (p : Box X Y) (h : q.Runs x m y) :
    (p.branch q).Runs (flagged false x) (m+1+1) y := by
  obtain ⟨a,ha,rfl⟩ := h
  have H := ((ha.snd (p.initial x)).snd (scratch Y false)).seq
    (delivered (Sum.inr ∘ q.port) _ _)
  have B := Code.no flagRead
    (((p.code.fst q.R).snd (Flag Y)).join (deliver (Sum.inl ∘ p.port))) rfl H
  unfold Runs
  rw [branch_init]
  exact ⟨_,B,rfl⟩

end Box

end Study003.Register
