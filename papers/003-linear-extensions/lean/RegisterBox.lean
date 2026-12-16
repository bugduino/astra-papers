import RegisterLoops

/-! A finite program with named input and output ports. Its initial
registers must be empty or direct copies of input stacks. The only
output operation is selection of a register. -/
namespace Study003.Register
open Sweep

variable {X Y Z W : Type}

structure Box (X Y : Type) where
  R : Type
  fin : Fintype R
  load : R → Option X
  code : Code R
  port : Y → R

attribute [instance] Box.fin

def fromSlot (x : Stacks X) : Option X → List Bool
  | none => []
  | some i => x i

def move (f : X → Y) : Option X → Edit Y
  | none => .clear
  | some i => .copy (f i)

theorem move_ok (f : X → Y) (x : Stacks Y) (i : Option X) :
    applyEdit x (move f i) = fromSlot (x ∘ f) i := by cases i <;> rfl

namespace Box
variable (p : Box X Y)

def initial (x : Stacks X) : Stacks p.R := fromSlot x ∘ p.load

def Runs (x : Stacks X) (m : ℕ) (y : Stacks Y) :=
  ∃ z, p.code.Runs (p.initial x) m z ∧ z ∘ p.port = y

def atom [Fintype X] [Fintype Y] (f : Column X → Y → Edit X) : Box X Y where
  R := X ⊕ Y
  fin := inferInstanceAs (Fintype (X ⊕ Y))
  load := cat some (fun _ => none)
  port := Sum.inr
  code := Code.atom fun v => cat (Edit.copy ∘ Sum.inl) (rename Sum.inl ∘ f (v ∘ Sum.inl))

theorem basic [Fintype X] [Fintype Y] (f : Column X → Y → Edit X) (x : Stacks X) :
    (atom f).Runs x 1 (act x (f (tops x))) := by
  refine ⟨_,Code.single _ _,?_⟩
  funext i
  exact rename_eq Sum.inl ((atom f).initial x) (f (tops x) i)

def parallel (q : Box Z W) : Box (X ⊕ Z) (Y ⊕ W) where
  R := p.R ⊕ q.R
  fin := inferInstanceAs (Fintype (p.R ⊕ q.R))
  load := cat (fun i => (p.load i).map Sum.inl) (fun j => (q.load j).map Sum.inr)
  port := cat (Sum.inl ∘ p.port) (Sum.inr ∘ q.port)
  code := (p.code.fst q.R).join (q.code.snd p.R)

def link (q : Box Y Z) : Code (p.R ⊕ q.R) :=
  Code.atom fun _ =>
    cat (Edit.copy ∘ Sum.inl) (move (Sum.inl ∘ p.port) ∘ q.load)

def seq (q : Box Y Z) : Box X Z where
  R := p.R ⊕ q.R
  fin := inferInstanceAs (Fintype (p.R ⊕ q.R))
  load := cat p.load (fun _ => none)
  port := Sum.inr ∘ q.port
  code := ((p.code.fst q.R).join (p.link q)).join (q.code.snd p.R)

theorem linked (q : Box Y Z) (a : Stacks p.R) (b : Stacks q.R) :
    (p.link q).Runs (cat a b) 1 (cat a (q.initial (a ∘ p.port))) := by
  let d : p.R ⊕ q.R → Edit (p.R ⊕ q.R) :=
    cat (Edit.copy ∘ Sum.inl) (move (Sum.inl ∘ p.port) ∘ q.load)
  have he : act (cat a b) d = cat a (q.initial (a ∘ p.port)) := by
    funext j
    cases j with
    | inl i => rfl
    | inr i => exact move_ok (Sum.inl ∘ p.port) (cat a b) (q.load i)
  rw [← he]
  exact Code.single (fun _ => d) _

variable {p} {x : Stacks X} {y : Stacks Y} {z : Stacks Z} {w : Stacks W} {m n : ℕ}

theorem Runs.seq {q : Box Y Z} (h : p.Runs x m y) (g : q.Runs y n z) :
    (p.seq q).Runs x (m+1+n) z := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := g
  let c : Stacks q.R := fun _ => []
  have init : (p.seq q).initial x = cat (p.initial x) c := by
    funext i
    cases i <;> rfl
  refine ⟨cat a b,?_,rfl⟩
  rw [init]
  exact ((ha.fst c).seq (linked p q a c)).seq (hb.snd a)

theorem Runs.par {q : Box Z W} (h : p.Runs x m y) (g : q.Runs z n w) :
    (p.parallel q).Runs (cat x z) (m+n) (cat y w) := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := g
  have init : (p.parallel q).initial (cat x z) = cat (p.initial x) (q.initial z) := by
    funext i
    cases i with
    | inl i =>
      change fromSlot (cat x z) ((p.load i).map Sum.inl) = fromSlot x (p.load i)
      cases p.load i <;> rfl
    | inr i =>
      change fromSlot (cat x z) ((q.load i).map Sum.inr) = fromSlot z (q.load i)
      cases q.load i <;> rfl
  refine ⟨cat a b,?_,?_⟩
  · rw [init]
    exact (ha.fst (q.initial z)).seq (hb.snd a)
  · funext i
    cases i <;> rfl
end Box

end Study003.Register
