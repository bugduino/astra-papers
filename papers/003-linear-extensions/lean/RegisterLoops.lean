import RegisterFrame

namespace Study003.Register
open Sweep
namespace Code
variable {I : Type} (b : Column I → Bool) (p q : Code I)

def choose : Code I where
  State := Option (p.State ⊕ q.State)
  fin := inferInstanceAs (Fintype (Option (p.State ⊕ q.State)))
  entry := none
  run
    | none,v =>
      (some (some (if b v then .inl p.entry else .inr q.entry)),Edit.copy)
    | some (.inl a),v =>
      let r := p.run a v
      (r.1.map (some ∘ Sum.inl),r.2)
    | some (.inr a),v =>
      let r := q.run a v
      (r.1.map (some ∘ Sum.inr),r.2)

variable {p q} {x y z : Stacks I} {m n : ℕ}

theorem left_path (q : Code I) {s : p.State} (h : p.Path s x m y) :
    (choose b p q).Path (some (.inl s)) x m y := by
  induction h with
  | stop e => exact Path.stop (by simp [choose,e])
  | more e _ ih => exact Path.more (by simp [choose,e]) ih

theorem right_path (p : Code I) {s : q.State} (h : q.Path s x m y) :
    (choose b p q).Path (some (.inr s)) x m y := by
  induction h with
  | stop e => exact Path.stop (by simp [choose,e])
  | more e _ ih => exact Path.more (by simp [choose,e]) ih

theorem yes (q : Code I) (hb : b (tops x) = true) (h : p.Runs x m y) :
    (choose b p q).Runs x (m+1) y :=
  Path.more (d:=Edit.copy) (by simp [choose,hb]) (left_path b q h)

theorem no (p : Code I) (hb : b (tops x) = false) (h : q.Runs x m y) :
    (choose b p q).Runs x (m+1) y :=
  Path.more (d:=Edit.copy) (by simp [choose,hb]) (right_path b p h)

def loop (p : Code I) : Code I where
  State := Option p.State
  fin := inferInstanceAs (Fintype (Option p.State))
  entry := none
  run
    | none,v => (if b v then some (some p.entry) else none,Edit.copy)
    | some a,v => let r := p.run a v; (some r.1,r.2)

theorem finish (p : Code I) (hb : b (tops x) = false) :
    (loop b p).Runs x 1 x :=
  Path.stop (d:=Edit.copy) (by simp [loop,hb])

theorem loop_path {s : p.State} (h : p.Path s x m y) (g : (loop b p).Runs y n z) :
    (loop b p).Path (some s) x (m+n) z := by
  induction h with
  | stop e =>
    rw [Nat.one_add]
    exact Path.more (by simp [loop,e]) g
  | more e _ ih =>
    rw [Nat.succ_add]
    exact Path.more (by simp [loop,e]) (ih g)

theorem again (hb : b (tops x) = true) (h : p.Runs x m y) (g : (loop b p).Runs y n z) :
    (loop b p).Runs x (m+n+1) z :=
  Path.more (d:=Edit.copy) (by simp [loop,hb]) (loop_path b h g)

#print axioms again
end Code

end Study003.Register
