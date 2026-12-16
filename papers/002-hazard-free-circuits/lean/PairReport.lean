import PairBucket

/-! The two halves of a parity report are stored consecutively, false
first. The parity gate reads the opposing report at the computed key. -/
namespace Hazard.Machine
open Cell Build Emit Build.Direct Hazard.Fast Recolor

theorem rec_words {k : ℕ} (r : Build.Report k) :
    record r = line (List.ofFn (fun j => Cell.flag (r (false,j))) ++
      List.ofFn (fun j => Cell.flag (r (true,j)))) := by
  simp [record,series,coordinates,List.product_cons,List.ofFn_eq_map,Function.comp_def]

theorem rec_read {k : ℕ} (r : Build.Report k) (v : Bool) (x : Fin k) :
    (Cell.right^[(if v then k else 0)+x.val] (record r)).left = Cell.flag (r (v,x)) := by
  let a := List.ofFn (fun j => Cell.flag (r (false,j)))
  let b := List.ofFn (fun j => Cell.flag (r (true,j)))
  have P : a.length = k := List.length_ofFn
  have Q : b.length = k := List.length_ofFn
  rw [rec_words,shift]
  change (line ((a++b).drop _)).left = _
  rw [List.drop_eq_getElem_cons (by rw [List.length_append,P,Q]; split <;> omega)]
  change (a++b)[(if v then k else 0)+x.val]'(by rw [List.length_append,P,Q]; split <;> omega) = _
  cases v
  · rw [List.getElem_append_left (by simp [P])]
    simp [a]
  · rw [List.getElem_append_right (by simp [P])]
    simp [b,P]

variable {I : Type} {t : Task I} {n k : I → ℕ}
    {c : ∀ i, Fin (n i) → Color} {p : ∀ i, Fin (n i)}
    {hash : ∀ i, Bool → Fin (n i) → Fin (k i)}
    {r : ∀ i, Build.Pair (k i)}

theorem Runs.bitAt {b : I → Bool} {x : ∀ i, Fin (k i)} {rs : ∀ i, Build.Report (k i)}
    (l : Count t k) (q : Runs t (fun i => record (rs i)))
    (u : Runs t (fun i => Cell.flag (b i))) (w : Runs t (fun i => index (x i))) :
    Runs t (fun i => Cell.flag (rs i (b i,x i))) := by
  have start : Count t (fun i => if b i then k i else 0) :=
    ⟨(Runs.cond u l.read Runs.empty).cast fun i => by cases b i <;> rfl,
      l.bound.mono fun i => by split <;> simp⟩
  have offset := start.plus (Count.mk (a:=fun i => (x i).val) w
    (l.bound.mono fun i => (x i).isLt.le))
  exact (q.slide offset.read offset.bound).fst.cast fun i => rec_read ..

theorem Painted.repair (h : Painted t c) (u : Buckets t hash) (l : Count t n)
    (b : Count t k) (v : Runs t (fun i => index (p i)))
    (msg : ∀ s, Runs t (fun i => record (r i s))) (a : Bool) :
    Writes t (fun i =>
      let m := key (hash i) (c i) (p i)
      Direct.binary m.1
        (Direct.parity (Build.rest (List.finRange (n i)) (hash i) (c i) (p i))
          (twist (r i (!m.1) m) a)) (Direct.input (p i) a)) := by
  let z (i : I) := key (hash i) (c i) (p i)
  have f : Runs t (fun i => Cell.flag (z i).1) := (h (.refl _) p v).snd
  have g : Runs t (fun i => index (z i).2) := u.atPos (p:=p) l.bound f v
  have W := f.neg.switch (f:=r) (e:=fun _ => record) msg
  have q := Runs.bitAt (rs:=fun i => r i (!(z i).1)) (x:=fun i => (z i).2) b W f g
  have T : Runs t (fun i => Cell.flag (twist (r i (!(z i).1) (z i)) a)) :=
    (Runs.cond q (Runs.literal (Cell.flag (!a))) (Runs.literal (Cell.flag a))).cast fun i => by
      unfold twist
      split <;> rfl
  have L := h.rest (p:=p) u l b.bound v
  exact Writes.binary f (Writes.parity (xs:=fun i =>
    Build.rest (List.finRange (n i)) (hash i) (c i) (p i)) L
    (l.bound.mono fun i => (List.length_filter_le _ _).trans List.length_finRange.le) T)
    (Writes.input (p:=p) v (Runs.literal (Cell.flag a)))

#print axioms Painted.repair

end Hazard.Machine
