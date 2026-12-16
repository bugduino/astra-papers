import OffsetCopy

/-! Lift the metered writer through both message exchanges, every
source copy and all the levels of the dynamic program. -/
namespace Hazard.Build.Costed.Alloc
open Direct Direct.Flat Emit Recolor Fast Public
variable {I C U V : Type} {m k b n : ℕ}

def fetch (l : Slots Digits) (x : Digits) : Writer I ℕ :=
  match (scan x l).1 with
  | none => put (.con false)
  | some i => done i

theorem fetch_ok (l : Slots Digits) (x : Digits) :
    Spec (I:=I) (fetch l x) (access l x) := by
  unfold fetch access
  cases (scan x l).1 with
  | none => exact put_ok (.con false)
  | some i => exact done_ok i

def route (p : Plan I C U V) (old : C) (i : I) (owner : Color) (f : C → Writer I ℕ) :=
  grid p.first fun x y => grid p.second fun a d =>
    match p.resolve old i owner x y a d with
    | .inl v => put (.con v)
    | .inr c => f c

theorem route_ok (p : Plan I C U V) (old : C) (i : I) (owner : Color)
    {f : C → Writer I ℕ} {g : C → Gen I} (h : ∀ c, Spec (f c) (g c)) :
    Spec (route p old i owner f) (move p old i owner g) := by
  apply grid_ok
  intro x y
  apply grid_ok
  intro a d
  cases p.resolve old i owner x y a d with
  | inl v => exact put_ok (.con v)
  | inr c => exact h c

variable [DecidableEq C] [DecidableEq I]

def markAt (cs : List C) (p : Plan I C U V) (all : List I) (hash : Bool → I → Fin k)
    (block : I → Fin m) (l : Slots Digits) (x : Digits) (r : Pair k)
    (i : I) (a : Bool) : Writer I ℕ :=
  let z := decode cs p.start m k x
  let c := combine block p.color z.1
  if c i = .U then
    let s := !a
    let work := if 0 < remaining z.2 s then
        route p (z.1 (block i)) i (paint s)
          (fun new => fetch l (Direct.Flat.update x (block i).val (cs.idxOf new) s))
      else put (.con (!s))
    bothSides s work (literal i a)
  else
    let t := key hash c i
    bothSides t.1 (xorList (rest all hash c i) (twist (r (!t.1) t) a)) (literal i a)

theorem markAt_ok (cs : List C) (p : Plan I C U V) (all : List I) (hash : Bool → I → Fin k)
    (block : I → Fin m) (l : Slots Digits) (x : Digits) (r : Pair k) (i : I) (a : Bool) :
    Spec (markAt cs p all hash block l x r i a) (literalCode cs p all hash block l x r i a) := by
  simp only [markAt,literalCode]
  split
  · apply combine_ok _ _ (literal_ok i a)
    split
    · exact route_ok _ _ _ _ (fun _ => fetch_ok _ _)
    · exact put_ok _
  · exact combine_ok _ (xor_ok _ _) (literal_ok i a)

abbrev MakeStep (I : Type) := Slots Digits → Digits → Writer I ℕ

def stepAt (cs : List C) (p : Plan I C U V) (src : Mem I) (all : List I)
    (msgs : List (Hazard.Build.Report k)) (hash : Bool → I → Fin k)
    (block : I → Fin m) : MakeStep I :=
  fun l x => grid msgs fun u v =>
    copyNet src (markAt cs p all hash block l x (fun t => if t then u else v))

theorem stepAt_ok (cs : List C) (p : Plan I C U V) (src : Mem I) (all : List I)
    (msgs : List (Hazard.Build.Report k)) (hash : Bool → I → Fin k) (block : I → Fin m)
    (l : Slots Digits) (x : Digits) :
    Spec (stepAt cs p src all msgs hash block l x) (stage cs p src all msgs hash block l x) :=
  grid_ok msgs (fun _ _ => copyNet_ok src (markAt_ok _ _ _ _ _ _ _ _))

def oneLevel (f : Digits → Writer I ℕ) : List Digits → Writer I (Slots Digits)
  | [] => done []
  | x :: xs => thenDo (oneLevel f xs) fun z =>
      thenDo (f x) (fun i => done ((x,i)::z))

omit [DecidableEq I] in
theorem oneLevel_ok {f : Digits → Writer I ℕ} {g : Digits → Gen I}
    (h : ∀ x, Spec (f x) (g x)) (xs : List Digits) :
    Spec (oneLevel f xs) (Direct.row g xs) := by
  induction xs with
  | nil => exact done_ok []
  | cons x xs ih => exact ih.seq fun z => (h x).seq fun i => done_ok ((x,i)::z)

def allLevels (keys : List Digits) (f : MakeStep I) : ℕ → Writer I (Slots Digits)
  | 0 => done []
  | d+1 => thenDo (allLevels keys f d) fun z => oneLevel (f z) keys

omit [DecidableEq I] in
theorem allLevels_ok (keys : List Digits) {f : MakeStep I} {g : ActionCode I}
    (h : ∀ l x, Spec (f l x) (g l x)) (d : ℕ) :
    Spec (allLevels keys f d) (Direct.Flat.run keys g d) := by
  induction d with
  | zero => exact done_ok []
  | succ d ih => exact ih.seq fun z => oneLevel_ok (h z) keys

def region (cs : List C) (p : Plan I C U V) (src : Mem I) (all : List I)
    (msgs : List (Hazard.Build.Report k)) (keys : List Digits) (hash : Bool → I → Fin k)
    (block : I → Fin m) :=
  thenDo (allLevels keys (stepAt cs p src all msgs hash block) (2*k+1)) fun l =>
    fetch l (freshKey (cs.idxOf p.start) m k)

theorem region_ok (cs : List C) (p : Plan I C U V) (src : Mem I) (all : List I)
    (msgs : List (Hazard.Build.Report k)) (keys : List Digits) (hash : Bool → I → Fin k)
    (block : I → Fin m) :
    Spec (region cs p src all msgs keys hash block) (localCode cs p src all msgs keys hash block) :=
  (allLevels_ok keys (stepAt_ok cs p src all msgs hash block) (2*k+1)).seq
    fun l => fetch_ok l _

def complete (sc : Schedule n k b) (p : Plan (Fin n) C U V) (cs : List C) (src : Mem (Fin n)) :=
  let keys := codes cs p.start (Packing.blockLimit k b) k
  grid sc.hashes fun f g => chain false
    (fun part => region cs p src (List.finRange n) (reports k) keys
      (fun v => if v then f else g) part) (sc.parts f)

theorem complete_ok (sc : Schedule n k b) (p : Plan (Fin n) C U V) (cs : List C)
    (src : Mem (Fin n)) : Spec (complete sc p cs src) (assembleRows sc p cs src) :=
  grid_ok sc.hashes fun _ _ => chain_ok false (fun _ => region_ok _ _ _ _ _ _ _ _) _

#print axioms complete_ok

end Hazard.Build.Costed.Alloc
