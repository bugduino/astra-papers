import KeyScan

/-!
Run the actual gate generator using compact state records, explicit
counter decrements and sequential scans. Exact list equality preserves
the order of gates and the chosen reference when two keys coincide.
-/
namespace Hazard.Build.Direct.Flat
open Emit Recolor Fast Public
variable {C I U V : Type} {m k n b : ℕ} [DecidableEq C]

def recode (cs : List C) (z : Mem I × Slots (State m C k)) :=
  (z.1,coded cs z.2)

theorem row_match (cs : List C) (g : Digits → Gen I) (f : State m C k → Gen I)
    (h : ∀ x, g (encode cs x) = f x) (ls : List (State m C k)) (s : Mem I) :
    row g (ls.map (encode cs)) s = recode cs (row f ls s) := by
  induction ls with
  | nil => rfl
  | cons x ls ih =>
    rw [List.map_cons,row,ih,h,row]
    rfl

abbrev ActionCode (I : Type) := Slots Digits → Digits → Gen I

def run (keys : List Digits) (f : ActionCode I) : ℕ → Mem I → Mem I × Slots Digits
  | 0,s => (s,[])
  | d+1,s =>
    let z := run keys f d s
    row (f z.2) keys z.1

theorem run_match (cs : List C) (g : ActionCode I) (f : Action (State m C k) I)
    (h : ∀ l x, g (coded cs l) (encode cs x) = f x (saved l))
    (ls : List (State m C k)) (d : ℕ) (s : Mem I) :
    run (ls.map (encode cs)) g d s = recode cs (buffers ls f d s) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [run,ih,buffers]
    exact row_match cs _ _ (h _) _ _

section
variable [DecidableEq I]

def literalCode (cs : List C) (p : Plan I C U V) (all : List I) (hash : Bool → I → Fin k)
    (block : I → Fin m) (l : Slots Digits) (x : Digits) (r : Pair k) (i : I) (a : Bool) : Gen I :=
  let z := decode cs p.start m k x
  let c := combine block p.color z.1
  if c i = .U then
    let s := !a
    let work := if 0 < remaining z.2 s then
        move p (z.1 (block i)) i (paint s)
          (fun new => access l (update x (block i).val (cs.idxOf new) s))
      else constant (!s)
    binary s work (input i a)
  else
    let m := key hash c i
    binary m.1 (parity (rest all hash c i) (twist (r (!m.1) m) a)) (input i a)

def stage (cs : List C) (p : Plan I C U V) (src : Mem I) (all : List I)
    (msgs : List (Report k)) (hash : Bool → I → Fin k) (block : I → Fin m) : ActionCode I :=
  fun l x => both msgs fun u v =>
    replicateNet src (literalCode cs p all hash block l x (fun t => if t then u else v))

theorem stage_eq (cs : List C) (full : ∀ c, c ∈ cs) (p : Plan I C U V) (src : Mem I)
    (all : List I) (msgs : List (Report k)) (hash : Bool → I → Fin k) (block : I → Fin m)
    (l : Slots (State m C k)) (x : State m C k) :
    stage cs p src all msgs hash block (coded cs l) (encode cs x) =
      roundAt p src all msgs hash block x (saved l) := by
  have H (r : Pair k) :
      literalCode cs p all hash block (coded cs l) (encode cs x) r =
        mark p all hash block x (saved l) r := by
    funext i a
    have e (new : C) (v : Bool) :
        update (encode cs x) (block i).val (cs.idxOf new) v =
          encode cs (child block x v i new) := update_eq _ _ _ _ _ _
    simp only [literalCode,mark,decode_eq cs p.start full,e,access_eq cs p.start full]
  simp only [stage,roundAt,H]

def localCode (cs : List C) (p : Plan I C U V) (src : Mem I) (all : List I)
    (msgs : List (Report k)) (keys : List Digits) (hash : Bool → I → Fin k)
    (block : I → Fin m) : Gen I := fun s =>
  let z := run keys (stage cs p src all msgs hash block) (2*k+1) s
  access z.2 (freshKey (cs.idxOf p.start) m k) z.1

theorem local_eq (cs : List C) (full : ∀ c, c ∈ cs) (p : Plan I C U V) (src : Mem I)
    (all : List I) (msgs : List (Report k)) (keys : List (State m C k))
    (hash : Bool → I → Fin k) (block : I → Fin m) :
    localCode cs p src all msgs (keys.map (encode cs)) hash block =
      sectionCode p src all msgs keys hash block := by
  funext s
  unfold localCode sectionCode readRoot
  rw [run_match cs _ _ (stage_eq cs full p src all msgs hash block)]
  simp only [recode,fresh_eq,access_eq cs p.start full]

end

def codes (cs : List C) (start : C) (m k : ℕ) :=
  (states cs start m k).map (encode cs)

def assembleRows (sc : Schedule n k b) (p : Plan (Fin n) C U V)
    (cs : List C) (src : Mem (Fin n)) : Gen (Fin n) :=
  let keys := codes cs p.start (Packing.blockLimit k b) k
  both sc.hashes fun f g => many false
    (fun part => localCode cs p src (List.finRange n) (reports k) keys
      (fun v => if v then f else g) part) (sc.parts f)

theorem assemble_eq (sc : Schedule n k b) (p : Plan (Fin n) C U V)
    (cs : List C) (src : Mem (Fin n)) (full : ∀ c, c ∈ cs) :
    assembleRows sc p cs src = assemble sc p cs src := by
  simp only [assembleRows,assemble,codes,local_eq cs full]

def renderRows (sc : Schedule n k b) (kit : Kit n b) (src : Mem (Fin n)) :=
  letI := kit.field
  letI := kit.eqK
  letI := kit.eqD
  letI := kit.eqJ
  letI := kit.sizeD
  finish (assembleRows sc (menu kit.data) (indices kit.data) src)

theorem render_eq (sc : Schedule n k b) (kit : Kit n b) (src : Mem (Fin n)) :
    renderRows sc kit src = render sc kit src := by
  letI := kit.field
  letI := kit.eqK
  letI := kit.eqD
  letI := kit.eqJ
  letI := kit.sizeK
  letI := kit.sizeD
  letI := kit.sizeJ
  exact congrArg finish (assemble_eq _ _ _ _ (indices_all kit.good))

def emitRows (n k : ℕ) (hk : 1 ≤ k) (hn : k ≤ n) (src : Mem (Fin n)) :=
  renderRows (Tables.scheduleFor n k hk hn).val (concreteKit (Packing.enough n)) src

theorem emit_eq (n k : ℕ) (hk : 1 ≤ k) (hn : k ≤ n) (src : Mem (Fin n)) :
    emitRows n k hk hn src = emit n k hk hn src := render_eq _ _ _

#guard (scan [3,0,1] [([3,0,11],5),([3,0,1],7),([3,0,1],9)]).1 == some 7
#guard (scan [0,0,1] [([1,0,1],2)]).1 == none
#guard update [1,0,3,4] 1 7 false == [0,0,3,7]
#guard update [1,0,3,4] 0 6 true == [1,0,6,4]
#print axioms emitRows
#print axioms emit_eq

end Hazard.Build.Direct.Flat
