import RegisterCase

/-! A destructive scan consumes one bit before running the body.
Live stack contents pass through an explicit input and output move.
No reset assumption on the scratch registers is needed. -/
namespace Study003.Register
open Sweep

def stream (bs : List Bool) (x : Stacks X) : Stacks (Flag X) := cat (fun _ => bs) x

namespace Box
variable {X J : Type} (p : Box (Flag X) X)

abbrev Storage := Flag X ⊕ p.R

def route (b : Bool) : Option (Flag X) → Edit (Storage p)
  | none => .clear
  | some (.inl _) => .bit b
  | some (.inr i) => .copy (.inl (.inr i))

def beginEdit (v : Column (Storage p)) : Storage p → Edit (Storage p) :=
  cat (cat (fun _ => .pop (.inl (.inl ()))) (fun i => .copy (.inl (.inr i))))
    (p.route (flagRead v) ∘ p.load)

def endEdit : Storage p → Edit (Storage p) :=
  cat (cat (fun _ => .copy (.inl (.inl ()))) (fun i => .copy (.inr (p.port i))))
    (Edit.copy ∘ Sum.inr)

def body := ((Code.atom p.beginEdit).join (p.code.snd (Flag X))).join
  (Code.atom fun _ => p.endEdit)

def more (v : Column (Storage p)) := (v (.inl (.inl ()))).isSome

theorem begin_ok (b : Bool) (bs : List Bool) (x : Stacks X) (r : Stacks p.R) :
    (Code.atom p.beginEdit).Runs (cat (stream (b::bs) x) r) 1
      (cat (stream bs x) (p.initial (flagged b x))) := by
  let z := cat (stream (b::bs) x) r
  have H : act z (p.beginEdit (tops z)) = cat (stream bs x) (p.initial (flagged b x)) := by
    funext j
    rcases j with ((g | i) | j)
    · rfl
    · rfl
    · change applyEdit z (p.route b (p.load j)) = fromSlot (flagged b x) (p.load j)
      rcases p.load j with (_ | (_ | _)) <;> rfl
  rw [← H]
  exact Code.single _ _

theorem end_ok (bs : List Bool) (x : Stacks X) (r : Stacks p.R) :
    (Code.atom (fun _ => p.endEdit)).Runs (cat (stream bs x) r) 1
      (cat (stream bs (r ∘ p.port)) r) := by
  have H : act (cat (stream bs x) r) p.endEdit = cat (stream bs (r ∘ p.port)) r := by
    funext j
    rcases j with ((_ | _) | _) <;> rfl
  rw [← H]
  exact Code.single _ _

/-- A scan of the empty string still tests for the end of input. -/
def scan [Fintype X] : Box (Flag X) X where
  R := Storage p
  fin := inferInstanceAs (Fintype (Flag X ⊕ p.R))
  load := cat some (fun _ => none)
  port := Sum.inl ∘ Sum.inr
  code := Code.loop p.more p.body

def Cycle (bs : List Bool) (x : Stacks X) (n : ℕ) (y : Stacks X) :=
  ∀ r : Stacks p.R, ∃ t : Stacks p.R, (Code.loop p.more p.body).Runs
    (cat (stream bs x) r) n (cat (stream [] y) t)

theorem nil (x : Stacks X) : p.Cycle [] x 1 x :=
  fun r => ⟨r,Code.finish p.more p.body rfl⟩

variable {p} {b : Bool} {bs : List Bool} {x y z : Stacks X} {m n : ℕ}

theorem cons (h : p.Runs (flagged b x) m y) (g : p.Cycle bs y n z) :
    p.Cycle (b::bs) x (1+m+1+n+1) z := by
  obtain ⟨u,hu,rfl⟩ := h
  intro r
  obtain ⟨t,ht⟩ := g u
  have a := ((p.begin_ok b bs x r).seq (hu.snd (stream bs x))).seq (p.end_ok bs x u)
  exact ⟨t,Code.again p.more rfl a ht⟩

theorem close [Fintype X] (g : p.Cycle bs x n y) : p.scan.Runs (stream bs x) n y := by
  obtain ⟨t,ht⟩ := g (fun _ => [])
  have init : p.scan.initial (stream bs x) = cat (stream bs x) (fun _ => []) := by
    funext j
    cases j <;> rfl
  unfold Runs
  rw [init]
  exact ⟨_,ht,rfl⟩

#print axioms cons
end Box

end Study003.Register
