import PairPicks

/-! Block names are positions in the concatenated group lists. -/
namespace Hazard.Machine
open Cell Build Tables Packing Costed.ScheduleRows
variable {I : Type} {t : Task I} {x : Access t compiler}
    {v : ∀ i, Profile (x i).k (x i).width}

def partCode {k b : ℕ} {v : Profile k b} (p : Parts v) :=
  Cell.pair (index p.fst) (index p.snd)

theorem partCheck : Checks t (fun i => partCode (v:=v i)) := by
  intro J s a p q u w
  have B := countK.bound.pull (x.comp a)
  have bd (p : ∀ j, Parts (v (a j))) (z : ∀ j, ℕ) (hz : ∀ j, z j ∈ partKey (v (a j)) (p j))
      (h : Runs s (fun j => num (z j))) : Count s z :=
    ⟨h,B.mono fun j => part_limit _ _ _ (hz j)⟩
  have P := (bd p (fun j => (p j).fst.val) (by simp [partKey]) u.fst).eq
    (bd q (fun j => (q j).fst.val) (by simp [partKey]) w.fst)
  have Q := (bd p (fun j => (p j).snd.val) (by simp [partKey]) u.snd).eq
    (bd q (fun j => (q j).snd.val) (by simp [partKey]) w.snd)
  apply (P.and Q).cast
  intro j
  have E : p j = q j ↔ partKey _ (p j) = partKey _ (q j) := (part_inj _).eq_iff.symm
  simp [E,partKey]

theorem raw_program (h : Runs t (fun i => loadCode (v i))) :
    Runs t (fun i => series partCode (rawParts (v i)).out) := by
  simp only [rawParts,Costed.gather_eq,groupParts,Costed.collect_eq]
  have G := group_count.pull x
  apply Runs.flat _ (Runs.range G) (by simpa using G.bound)
  intro J s a j _ u
  have P : Count s (fun i => (j i).val) :=
    ⟨u,(G.bound.pull a).mono fun _ => (j _).isLt.le⟩
  have W : Count s (fun i => ((v (a i)).val (j i)).val) :=
    ⟨Runs.coordinate (x:=fun i => (v (a i)).val) (e:=fun _ => index) (h.pull a) j P,
      (countK.bound.pull (x.comp a)).mono fun i => Nat.le_of_lt_succ ((v (a i)).val _).isLt⟩
  have D := (W.div (width_count.pull (x.comp a)) (fun _ => width_pos _)).succ
  constructor
  · apply Runs.map _ (Runs.range D) (by simpa using D.bound)
    exact fun b _ _ z => (u.pull b).both z
  · simpa only [List.length_map,List.length_finRange] using D.bound

def rawLabels {k b : ℕ} (v : Profile k b) (hb : 1 ≤ b) : Parts v ↪ Fin (blockLimit k b) :=
  labels (rawParts v).out (parts_all v) ((raw_length v).le.trans (parts_count v hb))

def routeFor (x : Case) (f : Hashes x.n x.k) (v : Profile x.k x.width)
    (c : Choices (localSet x) v) : Blocks x.n x.k x.width :=
  fun i => rawLabels v (width_pos x) (divide (coarse x.width f) c i)

theorem route_program {f : ∀ i, Hashes (x i).n (x i).k}
    {c : ∀ i, Choices (localSet (x i)) (v i)}
    (F : Runs t (fun i => vector index (f i))) (h : Runs t (fun i => loadCode (v i)))
    (C : Runs t (fun i => choiceCode (x:=x i) (v:=v i) (c i))) :
    Runs t (fun i => vector index (routeFor (x i) (f i) (v i) (c i))) := by
  have E : Checks t (fun i => partCode (v:=v i)) := partCheck
  have R := raw_program h
  have L : Fits t (fun i => (rawParts (v i)).out.length) :=
    ((liftSmall labels_small).pull x).mono fun i =>
      (raw_length _).le.trans (parts_count _ (width_pos _))
  apply Runs.buildArray _ (countN.pull x)
  intro J s a j P
  let g (i : J) := coarse (x (a i)).width (f (a i)) (j i)
  have D := width_count.pull (x.comp a)
  have U : Count s (fun i => (f (a i) (j i)).val) :=
    ⟨Runs.coordinate (x:=fun i => f (a i)) (e:=fun _ => index) (F.pull a) j P,
      (countK.bound.pull (x.comp a)).mono fun _ => (f _ _).isLt.le⟩
  have G : Count s (fun i => (g i).val) := U.div D (fun _ => width_pos _)
  have T := Runs.atIndex (f:=fun i l => vector index (c (a i) l).val) (j:=g) (C.pull a) G
  let m (i : J) := (c (a i) (g i)).val
  have W : Count s (fun i => (m i (j i)).val) := by
    refine ⟨Runs.coordinate (x:=m) (e:=fun _ => index) T j P,
      (countK.bound.pull (x.comp a)).mono ?_⟩
    exact fun i => (Nat.le_of_lt_succ (m i (j i)).isLt).trans
      (Nat.le_of_lt_succ ((v (a i)).val (g i)).isLt)
  have B := W.div D (fun _ => width_pos _)
  exact (Checks.pos (E.pull a) (R.pull a) (L.pull a)
    (x:=fun i => divide (coarse (x (a i)).width (f (a i))) (c (a i)) (j i))
    (G.read.both B.read)).read

#print axioms route_program

end Hazard.Machine
