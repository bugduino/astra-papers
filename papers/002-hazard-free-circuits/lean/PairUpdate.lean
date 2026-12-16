import PairReport

/-! Computing a color and choosing a continuation. A successful
change updates one table entry and decrements one counter. -/
namespace Hazard.Machine
open Cell Build Emit Build.Direct Hazard.Fast Recolor

variable {I J : Type} {t : Task I} {s : Task J} {n k m : I → ℕ} {C U V : I → Type}
    {e : ∀ i, C i → Cell} {u : ∀ i, U i → Cell} {v : ∀ i, V i → Cell}
    {p : ∀ i, Plan (Fin (n i)) (C i) (U i) (V i)}
    {hash : ∀ i, Bool → Fin (n i) → Fin (k i)} {block : ∀ i, Fin (n i) → Fin (m i)}
    {x : ∀ i, Key (Fin (m i)) (C i) (k i)} {pos : ∀ i, Fin (n i)}
    {prev : ∀ i, Key (Fin (m i)) (C i) (k i) → Write (n i)}

structure Frame (t : Task I) (p : ∀ i, Plan (Fin (n i)) (C i) (U i) (V i))
    (hash : ∀ i, Bool → Fin (n i) → Fin (k i)) (block : ∀ i, Fin (n i) → Fin (m i))
    (e : ∀ i, C i → Cell) (u : ∀ i, U i → Cell) (v : ∀ i, V i → Cell) : Prop where
  inputs : Count t n
  colors : Count t k
  parts : Count t m
  menu : Menu t p e u v
  buckets : Buckets t hash
  table : Runs t (fun i => vector index (block i))

theorem Frame.pull (h : Frame t p hash block e u v) (a : Access s t) :
    Frame s (fun j => p (a j)) (fun j => hash (a j)) (fun j => block (a j))
      (fun j => e (a j)) (fun j => u (a j)) (fun j => v (a j)) :=
  ⟨h.inputs.pull a,h.colors.pull a,h.parts.pull a,h.menu.pull a,
    fun b => (h.buckets b).pull a,h.table.pull a⟩

theorem Frame.position (h : Frame t p hash block e u v) (w : Runs t (fun i => index (pos i))) :
    Count t (fun i => (block i (pos i)).val) :=
  ⟨h.table.atIndex (f:=fun i j => index (block i j)) (j:=pos)
    ⟨w,h.inputs.bound.mono fun _ => (pos _).isLt.le⟩,
    h.parts.bound.mono fun i => (block i (pos i)).isLt.le⟩

theorem Frame.painted (h : Frame t p hash block e u v) (z : Runs t (fun i => state (e i) (x i))) :
    Painted t (fun i => combine (block i) (p i).color (x i).1) := by
  intro J s a r R
  have P := (h.pull a).position (pos:=r) R
  have Q := Runs.getColor (x:=fun j => x (a j)) (j:=fun j => block (a j) (r j))
    (e:=fun j => e (a j)) (z.pull a) P
  exact h.menu.color a (fun j => (x (a j)).1 (block (a j) (r j))) r Q R

abbrev keyCode {m k : ℕ} {C : Type} (e : C → Cell) := state (m:=m) (k:=k) e

theorem Frame.changed (h : Frame t p hash block e u v)
    (z : Runs t (fun i => state (e i) (x i))) (w : Runs t (fun i => index (pos i)))
    (f : Family t (fun i => keyCode (m:=m i) (k:=k i) (e i)) prev) (b : Bool) :
    Writes t (fun i =>
      if 0 < remaining (x i).2 b then
        Direct.move (p i) ((x i).1 (block i (pos i))) (pos i) (paint b)
          (fun y => prev i (Build.child (block i) (x i) b (pos i) y))
      else Direct.constant (!b)) := by
  have D := Runs.budgetAt (z:=fun i => (x i).2) z.snd b
  have B : Count t (fun i => remaining (x i).2 b) :=
    ⟨D,h.colors.bound.mono fun i => Nat.le_of_lt_succ ((x i).2 b).isLt⟩
  apply Writes.branch ((Count.const 0).lt B)
  · intro J r a Y
    have H := h.position (pos:=pos) w
    have P := Runs.getColor (j:=fun i => block i (pos i)) (e:=e) (x:=x) z H
    let g (j : J) (y : C (a j)) :=
      prev (a j) (Build.child (block (a j)) (x (a j)) b (pos (a j)) y)
    have G : Family r (fun j => e (a j)) g := by
      intro K q d y V
      let l := a.comp d
      exact f l _ (Runs.child (x:=fun i => x (l i)) (block:=fun i => block (l i))
        (p:=fun i => pos (l i)) (new:=y) (e:=fun i => e (l i))
        (h.parts.pull l) (z.pull l) (H.pull l) b V)
    apply ((h.menu.pull a).move (c:=fun j => (x (a j)).1 (block (a j) (pos (a j))))
      (pos:=fun j => pos (a j)) (paint b) G (P.pull a) (w.pull a)).cast
    intro j
    rw [if_pos (of_decide_eq_true (Y j))]
  · intro J r a N
    apply (Writes.constant (n:=fun j => n (a j)) (Runs.literal (Cell.flag (!b)))).cast
    intro j
    rw [if_neg (of_decide_eq_false (N j))]

#print axioms Frame.changed

end Hazard.Machine
