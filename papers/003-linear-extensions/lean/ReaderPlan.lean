import FeedRun

/-! The prefix creates two copies of n+1 and a counter for the n input
bits. Two nested scans then read the square and one extra witness bit. -/
namespace Study003.Feed.Reader
open Sweep Register
abbrev Bits := List Bool

inductive Slot where
  | count | width | rows | data | coin
  deriving Fintype

inductive Mode (S : Type) where
  | prefixOnes | test | getX | row | column | getY | extra | setup
  | drive : Option S → Mode S
  | result : Bool → Mode S
  deriving Fintype

def vec {A : Type} (a b c x y : A) : Slot → A
  | .count => a | .width => b | .rows => c | .data => x | .coin => y

variable (p : Study003.Stacks.Checker)
abbrev Id := Slot ⊕ p.R
abbrev Pc := Mode p.code.State

def stock (a b c x y : Bits) : Stacks (Id p) := cat (vec a b c x y) (fun _ => [])
def localEdits (d : Slot → Edit Slot) : Id p → Edit (Id p) :=
  cat (rename Sum.inl ∘ d) (fun _ => .clear)

def entry : Unit ⊕ Unit → Id p
  | .inl _ => .inl .data
  | .inr _ => .inl .coin

def select (s : Pc p) (bit : Bool) (v : Column (Id p)) : Pc p × (Id p → Edit (Id p)) :=
  match s with
  | .prefixOnes =>
    if bit then (.prefixOnes, localEdits p (vec (.push true .count) .clear .clear .clear .clear))
    else (.test, localEdits p (vec (.copy .count) (.push true .count) (.push true .count)
      .clear .clear))
  | .test =>
    if (v (.inl .count)).isSome then
      (.getX,localEdits p (vec (.pop .count) (.copy .width) (.copy .rows) (.copy .data) .clear))
    else (.row,Edit.copy)
  | .getX => (.test,localEdits p (vec (.copy .count) (.copy .width) (.copy .rows)
      (.push bit .data) .clear))
  | .row =>
    if (v (.inl .rows)).isSome then
      (.column,localEdits p (vec (.copy .width) (.copy .width) (.pop .rows) (.copy .data) (.copy .coin)))
    else (.extra,Edit.copy)
  | .column =>
    if (v (.inl .count)).isSome then
      (.getY,localEdits p (vec (.pop .count) (.copy .width) (.copy .rows) (.copy .data) (.copy .coin)))
    else (.row,Edit.copy)
  | .getY => (.column,localEdits p (vec (.copy .count) (.copy .width) (.copy .rows)
      (.copy .data) (.push bit .coin)))
  | .extra => (.setup,localEdits p (vec .clear .clear .clear (.copy .data) (.push bit .coin)))
  | .setup => (.drive (some p.code.entry),cat (fun _ => .clear) (move (entry p) ∘ p.load))
  | .drive (some r) =>
    let z := (p.code.snd Slot).run r v
    (.drive z.1,z.2)
  | .drive none => (.result ((v (.inr (p.port ()))).getD false),Edit.copy)
  | .result b => (.result b,Edit.copy)

def machine : Port (Pc p) (Id p) where
  output := .inr (p.port ())
  start := .prefixOnes
  stop | .result b => some b | _ => none
  pull | .prefixOnes | .getX | .getY | .extra => true | _ => false
  select := select p

abbrev From (s : Pc p) (x : Stacks (Id p)) (u : Bits) (t : ℕ) (b : Bits) :=
  Run (machine p) s x u t b

variable {p} {s : Pc p} {v : Stacks (Id p)} {w : Bits} {t : ℕ} {a : Bits}

theorem work (go : (machine p).stop s = none) (g : (machine p).pull s = false)
    {q : Pc p} {x : Stacks (Id p)}
    (h : (core (machine p) false).tick (s,v) = (q,x))
    (ok : From p q x w t a) : From p s v w (t+1) a := by
  apply Run.work go g
  rw [h]; exact ok

theorem read (b : Bool) (go : (machine p).stop s = none) (g : (machine p).pull s = true)
    {q : Pc p} {x : Stacks (Id p)}
    (h : (core (machine p) b).tick (s,v) = (q,x))
    (ok : From p q x w t a) : From p s v (b::w) (t+1) a := by
  apply Run.read go g
  rw [h]; exact ok

theorem drive {q : (p.code.snd Slot).State} {y : Stacks (Id p)}
    (h : (p.code.snd Slot).Path q v t y)
    (out : y (.inr (p.port ())) = a) :
    From p (.drive (some q)) v [] (t+1) a := by
  induction h with
  | @stop q x d h =>
    refine work rfl rfl (q:=.drive none) (x:=Register.act x d) ?_ ?_
    · change ((.drive ((p.code.snd Slot).run q (tops x)).1 : Pc p),
        Register.act x ((p.code.snd Slot).run q (tops x)).2) = _
      rw [h]
    · subst a
      exact Run.work rfl rfl (Run.done rfl rfl)
  | @more q x r d t z h _ ih =>
    refine work rfl rfl ?_ (ih out)
    change ((.drive ((p.code.snd Slot).run q (tops x)).1 : Pc p),
      Register.act x ((p.code.snd Slot).run q (tops x)).2) = _
    rw [h]

theorem install {xs ys : Bits}
    (h : p.Runs (Study003.Stacks.encode (xs,ys)) t (fun _ => a)) :
    From p .setup (stock p [] [] [] xs ys) [] (t+2) a := by
  obtain ⟨z,h,hz⟩ := h
  have E : (cat (fun _ : Slot => []) z) (.inr (p.port ())) = a := congrFun hz ()
  refine work rfl rfl ?_ (drive (p:=p) (h.snd (fun _ => [])) E)
  refine Prod.ext rfl ?_
  funext i
  cases i with
  | inl i => rfl
  | inr i =>
    change applyEdit (stock p [] [] [] xs ys) (move (entry p) (p.load i)) =
      fromSlot (Study003.Stacks.encode (xs,ys)) (p.load i)
    rcases p.load i with (_ | (_ | _)) <;> rfl

end Study003.Feed.Reader
