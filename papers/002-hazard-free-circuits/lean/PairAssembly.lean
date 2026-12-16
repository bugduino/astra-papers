import PairSection

/-! Running the outer loops and writing the final gate. A schedule
has two producers. One enumerates hashes, the other enumerates all
partitions for a given hash. -/
namespace Hazard.Machine
open Cell Build Emit Build.Direct Hazard.Fast Recolor Packing

variable {I J : Type} {t : Task I} {s : Task J} {n k m : I → ℕ} {C U V : I → Type}
    {e : ∀ i, C i → Cell} {u : ∀ i, U i → Cell} {v : ∀ i, V i → Cell}
    {p : ∀ i, Plan (Fin (n i)) (C i) (U i) (V i)}
    {hash : ∀ i, Bool → Fin (n i) → Fin (k i)} {block : ∀ i, Fin (n i) → Fin (m i)}
    {x : ∀ i, Key (Fin (m i)) (C i) (k i)} {pos : ∀ i, Fin (n i)}
    {prev : ∀ i, Key (Fin (m i)) (C i) (k i) → Write (n i)}

variable {b : I → ℕ} {cs : ∀ i, List (C i)} {src : ∀ i, Bank (n i)}
    {sc : ∀ i, Schedule (n i) (k i) (b i)}

structure Routes (t : Task I) (sc : ∀ i, Schedule (n i) (k i) (b i)) : Prop where
  hashes : Runs t (fun i => series (vector index) (sc i).hashes)
  len : Fits t (fun i => (sc i).hashes.length)
  parts : ∀ {J : Type} {s : Task J} (a : Access s t) (f : ∀ j, Hashes (n (a j)) (k (a j))),
    Runs s (fun j => vector index (f j)) →
    Runs s (fun j => series (vector index) ((sc (a j)).parts (f j))) ∧
    Fits s (fun j => ((sc (a j)).parts (f j)).length)

theorem Routes.assemble [∀ i, DecidableEq (C i)] (h : Routes t sc) (g : Menu t p e u v)
    (N : Count t n) (K : Count t k) (M : Count t (fun i => blockLimit (k i) (b i)))
    (srcOK : Source t src) (eq : Checks t e) (colors : Runs t (fun i => series (e i) (cs i)))
    (len : Fits t (fun i => (cs i).length)) (pos : ∀ i, 0 < (cs i).length)
    (size : Fits t (fun i => (cs i).length^(blockLimit (k i) (b i))))
    (exp : Fits t (fun i => 2^(2*k i))) :
    Writes t (fun i => Direct.assemble (sc i) (p i) (cs i) (src i)) := by
  apply Writes.exchange (xs:=fun i => (sc i).hashes) (e:=fun _ => vector index) h.hashes h.len
  intro J s a f d _ _ q w
  have P := h.parts a f q
  apply Writes.many (xs:=fun j => (sc (a j)).parts (f j)) (e:=fun _ => vector index) false P.1 P.2
  intro L l y block _ z
  let j := a.comp y
  let hash (i : L) (v : Bool) := if v then f (y i) else d (y i)
  have D : Buckets l hash := by
    intro bit
    cases bit
    · exact w.pull y
    · exact q.pull y
  have F : Frame l (fun i => p (j i)) hash block (fun i => e (j i))
      (fun i => u (j i)) (fun i => v (j i)) :=
    ⟨N.pull j,K.pull j,M.pull j,g.pull j,D,z⟩
  exact F.sectionCode (cs:=fun i => cs (j i)) (srcOK.pull j) (eq.pull j) (colors.pull j)
    (len.pull j) (fun _ => pos _) (size.pull j) (exp.pull j)

theorem Writes.finish {f : ∀ i, Write (n i)} (h : Writes t f)
    (B : Fits t (fun i => (Direct.finish (f i)).length)) :
    Runs t (fun i => tape (Direct.finish (f i))) := by
  let y (i : I) := f i []
  have U : Fits t (fun i => (y i).1.length) := B.mono (fun _ => Nat.le_succ _)
  have H := h.here (s:=fun _ => []) Runs.empty U
  have l := Runs.length (e:=fun _ => ins) (xs:=fun i => (y i).1) H.fst U
  have z := Runs.offset (s:=fun i => (y i).1) (d:=fun i => (y i).2) l H.snd
  have T := Runs.literal (t:=t) (Cell.flag true)
  exact (T.both (T.both (T.both (z.both z)))).both H.fst

#print axioms Routes.assemble
#print axioms Writes.finish

end Hazard.Machine
