import PairInstruction

/-! Copying shared source instructions into both polarities. The tail
is compiled once. Input indices refer to the saved list of pairs. -/
namespace Hazard.Machine
open Cell Build Emit Build.Direct

def point {I : Type} (t : Task I) (i : I) : Task Unit :=
  ⟨fun _ => t.env i,fun _ => t.base i,fun _ => t.large i⟩
def atPoint {I : Type} (t : Task I) (i : I) : Access (point t i) t :=
  ⟨fun _ => i,fun _ => rfl,Runs.input⟩

theorem cons_id {A : Type} (l : List A) : l.foldr List.cons [] = l := by
  induction l <;> simp_all

variable {m : ℕ} {f : Fin m → Bool → Write m}

def Rising (g : Write m) := ∀ s, s.length ≤ (g s).1.length

theorem take_grow (l : List Ids) (k : ℕ) (b : Bool) : Rising (m:=m) (takeId l k b) := by
  intro s
  unfold takeId
  cases l[k]?
  · exact Nat.le_succ _
  · exact le_rfl

theorem setup_grow (h : ∀ i b, Rising (f i b)) (l : List Ids) (b : Bool) (o : Op (Fin m)) :
    Rising (setUp f l b o) := by
  intro s
  cases o with
  | con _ => exact Nat.le_succ _
  | inp i => exact h i b _
  | neg k => exact take_grow ..
  | gate _ i j =>
    exact (take_grow l i b s).trans
      ((take_grow (m:=m) l j b _).trans (Nat.le_succ _))

theorem pop_suffix (h : ∀ i b, Rising (f i b)) (s : Bank m) {u v : Bank m} (q : u <:+ v) :
    (populate f u s).1.length ≤ (populate f v s).1.length := by
  obtain ⟨xs,rfl⟩ := q
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    let z := populate f (xs ++ u) s
    exact ih.trans ((setup_grow h z.2 false x z.1).trans (setup_grow h z.2 true x _))

theorem valid_suffix {u v : Bank m} (q : u <:+ v) (h : valid v) : valid u := by
  obtain ⟨xs,rfl⟩ := q
  induction xs with
  | nil => exact h
  | cons _ xs ih => exact ih h.2

variable {I : Type} {t : Task I} {n : I → ℕ} {src : ∀ i, Bank (n i)}
    {g : ∀ i, Fin (n i) → Bool → Write (n i)}

theorem Literals.grow (h : Literals t g) (i : I) (x : Fin (n i)) (b : Bool) :
    Rising (g i x b) :=
  (h (atPoint t i) (fun _ => x) b (Runs.literal (t:=point t i) (num x.val))).grows ()

theorem Writes.copy (h : Literals t g)
    (v : Runs t (fun i => tape (src i))) (len : Fits t (fun i => (src i).length))
    (ok : ∀ i, valid (src i)) :
    Writes t (fun i => replicateNet (src i) (g i)) := by
  constructor
  · intro i s
    have H := pop_suffix (h.grow i) s (show [] <:+ src i from List.nil_suffix)
    exact H.trans (take_grow _ 0 true _)
  intro J r a s w B
  let val (j : J) (l : Bank (n (a j))) := result (series ids) (populate (g (a j)) l (s j))
  have M : Fits r (fun j => (populate (g (a j)) (src (a j)) (s j)).1.length) :=
    B.mono (fun _ => take_grow _ 0 true _)
  have V : Runs r (fun j => val j ((src (a j)).foldr List.cons [])) := by
    apply Runs.fold (B:=fun j => Bank (n (a j))) (fun j => src (a j)) (fun _ => ins) val
      (fun _ => []) (fun _ => List.cons) (v.pull a) (len.pull a) (w.both Runs.empty)
    intro K q z x us hs u y
    simp only [cons_id] at y ⊢
    let d := a.comp z
    let p (k : K) := populate (g (d k)) (us k) (s (z k))
    have L : Fits q (fun k => (us k).length) :=
      (len.pull d).mono fun k => ((List.suffix_cons _ _).trans (hs k)).length_le
    have D (k : K) : (x k).readyAt (us k).length := (valid_suffix (hs k) (ok _)).1
    have T : Runs q (fun k => series ids (p k).2) := y.snd
    have R := signed (f:=fun k b => setUp (g (d k)) (p k).2 b (x k))
      (Writes.dispatch (h.pull d) u T L D) (fun k => (p k).1) y.fst
      ((M.pull z).mono (fun k => pop_suffix (h.grow _) _ (hs k)))
    exact R.fst.both (R.snd.both T)
  simp only [cons_id] at V
  let A (j : J) := populate (g (a j)) (src (a j)) (s j)
  exact (Writes.take (n:=fun j => n (a j)) (l:=fun j => (A j).2)
    V.snd (Count.const 0) true).here (s:=fun j => (A j).1) V.fst B

#print axioms Writes.copy

end Hazard.Machine
