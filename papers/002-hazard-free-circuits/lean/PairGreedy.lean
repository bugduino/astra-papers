import PairVote

/-! Running the greedy sweep while retaining a concrete ordered list
for the remaining prescriptions. -/
namespace Hazard.Machine.Ink
open Cell Build BinaryField Recolor Packing Public
variable {I : Type} {t : Task I} {x : Access t compiler}

def init (a : Case) := Greedy.requests (K a) (a.width+1)
def rounds (a : Case) := (3*Fintype.card (K a)+1)*3^(2*(a.width+1))
def sweep (a : Case) (m : ℕ) := Greedy.sweep (a.width+1) (letters a) m (init a)
def palette (a : Case) := Greedy.maps (a.width+1) (letters a)
def step (a : Case) (m : ℕ) :=
  Cell.pair (series (paint a) (sweep a m).1) (live a (sweep a m).2)

theorem start : Runs compiler (fun a => live a (init a)) := by
  let p (a : Case) (z : Request (K a)) := decide (z.1.card ≤ 2*(a.width+1))
  have L := (Count.const 2).times width_count.succ
  have H := Runs.select p allRows_program allRows_len (fun x z _ w =>
    (size (x:=x) (s:=fun i => (z i).1) w.fst).le (L.pull x))
  exact H.cast fun i => by simp [init,live,listing,Greedy.requests,p]

theorem rounds_count : Count compiler rounds :=
  (((Count.const 3).times width_count.order).succ).times threshold

theorem snoc (a : Case) (m : ℕ) (S : Rows a) :
    let z := Greedy.sweep (a.width+1) (letters a) m S
    Greedy.sweep (a.width+1) (letters a) (m+1) S =
      (z.1 ++ [pick a z.2],Greedy.rest (a.width+1) (letters a) z.2) := by
  induction m generalizing S with
  | zero => rfl
  | succ m ih =>
    dsimp only
    rw [Greedy.sweep,ih,Greedy.sweep]
    rfl

theorem palette_program : Runs compiler (fun a => series (paint a) (palette a)) := by
  have H : Runs compiler (fun a => step a (rounds a)) := by
    apply Runs.repeat rounds step rounds_count.read rounds_count.bound (Runs.empty.both start)
    intro J s x m le _ z
    let r (i : J) := (sweep (x i) (m i)).2
    have U := pick_program (x:=x) (r:=r) z.snd
    have V := keep (x:=x) (r:=r) (f:=fun i => pick (x i) (r i)) false z.snd U
    have L : Fits s (fun i => (sweep (x i) (m i)).1.length) :=
      (rounds_count.bound.pull x).mono fun i =>
        (Greedy.sweep_basic _ _ _ _).1.le.trans (le i).le
    have P := Runs.append (e:=fun i => paint (x i)) (ys:=fun i => [pick (x i) (r i)])
      z.fst L (U.both Runs.empty)
    apply (P.both V).cast
    intro i
    unfold step sweep
    rw [snoc]
    simp only [Greedy.rest,Bool.not_eq_true,r,pick,sweep]
  exact plain.both H.fst

theorem palette_count : Count compiler (fun a => (palette a).length) :=
  rounds_count.succ.cast fun _ => (Greedy.maps_len _ _).symm

abbrev Idx (a : Case) := Fin (palette a).length

theorem apply_program {j : ∀ i, Idx (x i)} {p : ∀ i, K (x i)}
    (h : Runs t (fun i => index (j i))) (u : Runs t (fun i => elem (p i))) :
    Runs t (fun i => shade ((palette (x i)).get (j i) (p i))) :=
  readPaint (x:=x) (f:=fun i => (palette (x i)).get (j i)) (p:=p)
    (Runs.present (palette_program.pull x) j
      ⟨h,(palette_count.bound.pull x).mono fun _ => (j _).isLt.le⟩) u

#print axioms palette_program

end Hazard.Machine.Ink
