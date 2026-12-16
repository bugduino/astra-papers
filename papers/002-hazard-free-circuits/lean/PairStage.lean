import PairUpdate

/-! A complete stage of the actual compiler. The literal selection
makes no reference to a Boolean assignment or to the set of stars. -/
namespace Hazard.Machine
open Cell Build Emit Build.Direct Hazard.Fast Recolor

variable {I J : Type} {t : Task I} {s : Task J} {n k m : I → ℕ} {C U V : I → Type}
    {e : ∀ i, C i → Cell} {u : ∀ i, U i → Cell} {v : ∀ i, V i → Cell}
    {p : ∀ i, Plan (Fin (n i)) (C i) (U i) (V i)}
    {hash : ∀ i, Bool → Fin (n i) → Fin (k i)} {block : ∀ i, Fin (n i) → Fin (m i)}
    {x : ∀ i, Key (Fin (m i)) (C i) (k i)} {pos : ∀ i, Fin (n i)}
    {prev : ∀ i, Key (Fin (m i)) (C i) (k i) → Write (n i)}

theorem Frame.mark {r : ∀ i, Build.Pair (k i)} (h : Frame t p hash block e u v)
    (z : Runs t (fun i => state (e i) (x i))) (w : Runs t (fun i => index (pos i)))
    (f : Family t (fun i => keyCode (m:=m i) (k:=k i) (e i)) prev)
    (msg : ∀ b, Runs t (fun i => record (r i b))) (b : Bool) :
    Writes t (fun i => Direct.mark (p i) (List.finRange (n i)) (hash i) (block i)
      (x i) (prev i) (r i) (pos i) b) := by
  let c (i : I) := combine (block i) (p i).color (x i).1
  have P := h.painted (x:=x) z
  have Q : Runs t (fun i => Cell.flag (decide (c i (pos i) = .U))) :=
    (P (.refl _) pos w).fst
  apply Writes.branch Q
  · intro J s a E
    have H := h.changed (x:=x) (pos:=pos) z w f (!b)
    have D := Writes.binary (Runs.literal (Cell.flag (!b))) H
      (Writes.input (p:=pos) w (Runs.literal (Cell.flag b)))
    apply (D.pull a).cast
    intro j
    have L := of_decide_eq_true (E j)
    unfold c at L
    simp only [Direct.mark,L,if_true]
  · intro J s a E
    have D := Painted.repair (c:=c) (p:=pos) (r:=r) P h.buckets h.inputs h.colors w msg b
    apply (D.pull a).cast
    intro j
    have L := of_decide_eq_false (E j)
    unfold c at L
    simp only [Direct.mark,L,if_false,c]

variable {src : ∀ i, Bank (n i)}

structure Source (t : Task I) (src : ∀ i, Bank (n i)) : Prop where
  data : Runs t (fun i => tape (src i))
  bound : Fits t (fun i => (src i).length)
  valid : ∀ i, Emit.valid (src i)

theorem Source.pull (h : Source t src) (a : Access s t) :
    Source s (fun j => src (a j)) := ⟨h.data.pull a,h.bound.pull a,fun _ => h.valid _⟩

theorem Frame.layer (h : Frame t p hash block e u v) (srcOK : Source t src)
    (msgs : Runs t (fun i => series record (Build.reports (k i))))
    (size : Fits t (fun i => (Build.reports (k i)).length)) :
    Layer t (fun i => keyCode (m:=m i) (k:=k i) (e i))
      (fun i => roundAt (p i) (src i) (List.finRange (n i)) (Build.reports (k i))
        (hash i) (block i)) := by
  intro J s a f H K q d y Y
  let g := a.comp d
  apply Writes.exchange (xs:=fun j => Build.reports (k (g j))) (e:=fun _ => record)
    (msgs.pull g) (size.pull g)
  intro L l z r w _ _ R W
  let j := g.comp z
  have S := srcOK.pull j
  apply Writes.copy _ S.data S.bound S.valid
  intro D t' b pos v Q
  let i := j.comp b
  let a' := z.comp b
  apply (h.pull i).mark (x:=fun s => y (a' s)) (pos:=pos) (Y.pull a') Q (H.pull (d.comp a'))
  intro flag
  cases flag
  · exact W.pull b
  · exact R.pull b

#print axioms Frame.layer

end Hazard.Machine
