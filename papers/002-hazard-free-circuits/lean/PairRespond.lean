import PairTrial

/-! The two rejection branches, the default for an empty search and
the transition to the newly selected point and map. -/
namespace Hazard.Machine.Ink
open Cell Build BinaryField Recolor Packing Public
variable {I : Type} {t : Task I} {x : Access t compiler}
open Fast
variable {c : ∀ i, C (x i)} {m : ∀ i, Fin (x i).n}
    {y z : ∀ i, U (x i)} {r l : ∀ i, V (x i)} {w : ∀ i, K (x i)}

def seek (a : Case) (c : C a) (m : Fin a.n) (o : Color)
    (y z : U a) (r l : V a) :=
  (order a).find? (pass a c m o y z r l)

def next (a : Case) (c : C a) (y z : U a) : Option (Trial a) → Bool ⊕ C a
  | none => .inl false
  | some (w,j) => .inr (path a c y z w,j)

theorem respond (a : Case) (c : C a) (m : Fin a.n) (o : Color)
    (y z : U a) (r l : V a) :
    (protocol a).resolve c m o y z r l =
      if check a c m y z true r then
        if check a c m y z false l then next a c y z (seek a c m o y z r l) else .inl true
      else .inl false := by
  let f := pass a c m o y z r l
  have E : Public.choose (palette a).get c.2 o (nodes a) (mark a c m y z)
      (fun v => if v then r else l) (order a) =
      (if check a c m y z true r then
        (if check a c m y z false l then (Sum.inr (Fast.Menu.scan f (order a)).1,
          (Fast.Menu.scan f (order a)).2) else (Sum.inl true,0)) else (Sum.inl false,0)) := rfl
  change Public.resolve (name a) (palette a).get (nodes a) (order a) c m o y z r l = _
  unfold Public.resolve
  dsimp only
  unfold mark path at E
  rw [E]
  by_cases h : check a c m y z true r = true
  · rw [if_pos h,if_pos h]
    by_cases g : check a c m y z false l = true
    · rw [if_pos g,if_pos g]
      simp only [seek,scan_find,f]
      cases ((order a).find? (pass a c m o y z r l)) <;> rfl
    · rw [if_neg g,if_neg g]
  · rw [if_neg h,if_neg h]

theorem resolve_program (o : Color)
    (H : Runs t (fun i => key (x i) (c i))) (M : Runs t (fun i => index (m i)))
    (Y : Runs t (fun i => first (x i) (y i))) (Z : Runs t (fun i => first (x i) (z i)))
    (R : Runs t (fun i => second (x i) (r i))) (L : Runs t (fun i => second (x i) (l i))) :
    Runs t (fun i => answer (key (x i))
      ((protocol (x i)).resolve (c i) (m i) o (y i) (z i) (r i) (l i))) := by
  let u (i : I) := seek (x i) (c i) (m i) o (y i) (z i) (r i) (l i)
  have F : Runs t (fun i => optional (ticket (x i)) (u i)) := by
    apply Runs.find _ (order_program.pull x) (order_len.pull x)
    intro J s a w _ T
    exact pass_program (x:=x.comp a) (m:=fun i => m (a i)) (c:=fun i => c (a i))
      (y:=fun i => y (a i)) (z:=fun i => z (a i)) (r:=fun i => r (a i))
      (l:=fun i => l (a i)) (u:=w) o (H.pull a) (M.pull a) (Y.pull a) (Z.pull a)
      (R.pull a) (L.pull a) T
  have B : Runs t (fun i => answer (key (x i)) (next (x i) (c i) (y i) (z i) (u i))) := by
    apply Runs.option F
    · intro J s a w E T
      have W := path_program (x:=x.comp a) (c:=fun i => c (a i))
        (y:=fun i => y (a i)) (z:=fun i => z (a i)) (w:=fun i => (w i).1)
        (H.pull a) (Y.pull a) (Z.pull a) T.fst
      exact ((Runs.literal (Cell.flag true)).both (W.both T.snd)).cast fun i => by rw [E];rfl
    · intro J s a E
      exact (Runs.literal (Cell.pair nil nil)).cast fun i => by rw [E];rfl
  have Q := check_program (x:=x) (c:=c) (m:=m) (y:=y) (z:=z) (r:=r) true H M Y Z R
  have P := check_program (x:=x) (c:=c) (m:=m) (y:=y) (z:=z) (r:=l) false H M Y Z L
  apply (Runs.cond Q (Runs.cond P B (Runs.literal (Cell.pair nil (Cell.flag true))))
    (Runs.literal (Cell.pair nil nil))).cast
  intro i
  rw [respond]
  split
  · split <;> rfl
  · rfl

#print axioms resolve_program

end Hazard.Machine.Ink
