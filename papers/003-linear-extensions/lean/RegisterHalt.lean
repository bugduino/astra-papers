import RegisterBox

/-! Running a program until a prescribed clock. The final control
bit remains unchanged at every later time. -/
namespace Study003.Register
open Sweep

namespace Code
variable {I : Type} (p : Code I) (i : I)

abbrev Counter := Option p.State ⊕ Bool

def processor : Processor p.Counter I where
  initial := .inl (some p.entry)
  accept := .inr true
  select
    | .inl (some q),v => let z := p.run q v; (.inl z.1,z.2)
    | .inl none,v => (.inr ((v i).getD false),Edit.copy)
    | .inr b,_ => (.inr b,Edit.copy)

theorem path {q : p.State} {x y : Stacks I} {m : ℕ} (h : p.Path q x m y) :
    (p.processor i).tick^[m] (.inl (some q),x) = (.inl none,y) := by
  induction h with
  | @stop a x d e =>
    change p.run a (col x 0) = _ at e
    simp only [Function.iterate_one,Processor.tick,processor,e]
    rfl
  | @more a x r d t z e _ ih =>
    rw [Function.iterate_succ_apply]
    have H : (p.processor i).tick (.inl (some a),x) = (.inl (some r),act x d) := by
      change p.run a (col x 0) = _ at e
      simp only [Processor.tick,processor,e]
      rfl
    rw [H,ih]

theorem fixed (x : Stacks I) (b : Bool) (n : ℕ) :
    (p.processor i).tick^[n] (.inr b,x) = (.inr b,x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    rfl

theorem padded {x y : Stacks I} {m n : ℕ} (h : p.Runs x m y) (le : m ≤ n) :
    (p.processor i).tick^[n+1] ((p.processor i).initial,x) =
      (.inr (((tops y) i).getD false),y) := by
  rw [show n+1 = n-m+1+m by omega,Function.iterate_add_apply]
  change (p.processor i).tick^[n-m+1]
    ((p.processor i).tick^[m] (.inl (some p.entry),x)) = _
  rw [path p i h,Function.iterate_succ_apply]
  exact fixed p i _ _ _

end Code

namespace Box
variable {X : Type} (p : Box X Unit)

def verifier := p.code.processor (p.port ())

theorem answer {x : Stacks X} {b : Bool} {m n : ℕ} (h : p.Runs x m (fun _ => [b]))
    (le : m ≤ n) :
    (p.verifier.tick^[n+1] (p.verifier.initial,p.initial x)).1 = p.verifier.accept ↔ b = true := by
  obtain ⟨y,hy,eq⟩ := h
  have H : (tops y (p.port ())).getD false = b := by
    change (y (p.port ()))[0]?.getD false = _
    rw [show y (p.port ()) = [b] from congrFun eq ()]; rfl
  unfold verifier
  rw [p.code.padded _ hy le,H]
  exact Sum.inr.inj_iff

#print axioms answer
end Box

end Study003.Register
