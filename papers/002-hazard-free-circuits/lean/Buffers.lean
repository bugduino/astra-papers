import Handles

/-!
Direct assembly of the successive state tables. A completed entry
contains a key and one integer address. Reusing an entry involves
no traversal of the expression to which its address points.
-/
namespace Hazard.Build.Direct
open Emit Recolor Fast
variable {I T A C U V : Type} {s t : Mem I} {k n b : ℕ}

abbrev Slots (T : Type) := List (T × ℕ)
abbrev Action (T I : Type) := T → (T → Gen I) → Gen I

def saved [DecidableEq T] (l : Slots T) (x : T) : Gen I :=
  match l with
  | [] => constant false
  | (key,i)::tail => if x = key then use i else saved tail x

def row (step : T → Gen I) : List T → Mem I → Mem I × Slots T
  | [], s => (s,[])
  | x::xs, s =>
    let z := row step xs s
    let fresh := step x z.1
    (fresh.1,(x,fresh.2)::z.2)

def buffers [DecidableEq T] (keys : List T) (act : Action T I) : ℕ → Mem I → Mem I × Slots T
  | 0, s => (s,[])
  | d+1, s =>
    let z := buffers keys act d s
    row (fun x => act x (saved z.2)) keys z.1

def Recorded (s : Mem I) : Slots T → Board T I → Prop
  | [], [] => True
  | (a,i)::l,(b,w)::v => a = b ∧ Has s i w.net ∧ Recorded s l v
  | _, _ => False

theorem Recorded.later {l : Slots T} {v : Board T I} (h : Recorded s l v)
    (k : Keeps s t) : Recorded t l v := by
  induction l generalizing v with
  | nil => cases v <;> exact h
  | cons a l ih =>
    cases v with
    | nil => exact False.elim h
    | cons b v => exact ⟨h.1,k _ _ h.2.1,ih h.2.2⟩

theorem row_ok {g : T → Gen I} {f : T → Wire I} (keys : List T) (hs : valid s)
    (hg : ∀ i, Makes s (g i) (f i)) :
    let a := row g keys s
    let out := keys.map fun x => (x,f x)
    Grows s a.1 (out.map fun z => z.2.cost).sum ∧ Recorded a.1 a.2 out := by
  induction keys with
  | nil => exact ⟨still hs,trivial⟩
  | cons x xs ih =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨z,hz⟩ := hg x _ p.ok p.saves
    simp only [row,List.map_cons,List.sum_cons]
    exact ⟨(p.thenDo z).le (Nat.add_comm ..).le,rfl,hz,hp.later z.saves⟩

section
variable [DecidableEq T]
theorem saved_ok {l : Slots T} {v : Board T I} (h : Recorded s l v) (x : T) :
    Makes s (saved l x) {previous v x with cost := 1} := by
  induction l generalizing v with
  | nil =>
    cases v with
    | nil => exact constant_ok _
    | cons => exact False.elim h
  | cons a l ih =>
    obtain ⟨a,i⟩ := a
    cases v with
    | nil => exact False.elim h
    | cons b v =>
      obtain ⟨b,w⟩ := b
      obtain ⟨rfl,mem,rec'⟩ := h
      rw [saved,previous]
      split
      · exact fun _ ok k => ⟨(still ok).le (by exact Nat.zero_le _),k _ _ mem⟩
      · exact ih rec'

def Follows (g : Action T I) (f : Step T I) :=
  ∀ s (p : T → Gen I) (q : T → Wire I),
    (∀ i, Makes s (p i) {q i with cost := 1}) →
    ∀ x, Makes s (g x p) (f x q)

variable {g : Action T I} {f : Step T I}

theorem buffers_ok (keys : List T) (d : ℕ) (hs : valid s) (h : Follows g f) :
    let a := buffers keys g d s
    Grows s a.1 (levels keys f d).2 ∧ Recorded a.1 a.2 (levels keys f d).1 := by
  induction d with
  | zero => exact ⟨still hs,trivial⟩
  | succ d ih =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨z,hz⟩ := row_ok keys p.ok (h _ _ _ (saved_ok hp))
    exact ⟨p.thenDo z,hz⟩

theorem hits {l : Slots T} {v : Board T I} (h : Recorded s l v) (x : T)
    (hx : x ∈ v.map Prod.fst) : ∃ i, (saved l x : Gen I) = use i ∧ Has s i (previous v x).net := by
  induction l generalizing v with
  | nil =>
    cases v with
    | nil => contradiction
    | cons => exact False.elim h
  | cons a l ih =>
    obtain ⟨a,i⟩ := a
    cases v with
    | nil => exact False.elim h
    | cons b v =>
      obtain ⟨b,w⟩ := b
      obtain ⟨rfl,mem,rec'⟩ := h
      rw [saved,previous]
      split
      · exact ⟨i,rfl,mem⟩
      · rename_i ne
        exact ih rec' ((List.mem_cons.mp hx).resolve_left ne)

def readRoot (keys : List T) (g : Action T I) (d : ℕ) (x : T) : Gen I := fun s =>
  let z := buffers keys g d s
  saved z.2 x z.1

theorem root_ok (keys : List T) (d : ℕ) {x : T} (hx : x ∈ keys) (h : Follows g f) :
    Makes s (readRoot keys g (d+1) x) (build keys f (d+1) x) := by
  intro t ht _
  obtain ⟨p,hp⟩ := buffers_ok keys (d+1) ht h
  obtain ⟨i,hi,mem⟩ := hits hp x (by simpa [levels,Function.comp_def] using hx)
  simp only [readRoot,hi]
  exact ⟨p,mem⟩

end

def choose (f : C → Gen I) : Bool ⊕ C → Gen I
  | .inl a => constant a
  | .inr c => f c

def move (p : Plan I C U V) (old : C) (i : I) (owner : Color) (f : C → Gen I) :=
  both p.first fun x y => both p.second fun a d => choose f (p.resolve old i owner x y a d)

theorem move_ok {f : C → Gen I} {w : C → Wire I} (p : Plan I C U V) (old i owner)
    (h : ∀ c, Makes s (f c) {w c with cost := 1}) :
    Makes s (move p old i owner f) (reroute p old i owner w) := by
  apply both_ok
  intro x y
  apply both_ok
  intro a d
  cases p.resolve old i owner x y a d with
  | inl => exact constant_ok _
  | inr c => exact h c

section
variable [DecidableEq I] [DecidableEq A]

def mark (p : Plan I C U V) (all : List I) (hash : Bool → I → Fin k)
    (block : I → A) (z : Key A C k) (prev : Key A C k → Gen I)
    (r : Pair k) (i : I) (a : Bool) : Gen I :=
  let c := combine block p.color z.1
  if c i = .U then
    let s := !a
    let work := if 0 < remaining z.2 s then
        move p (z.1 (block i)) i (paint s) (fun new => prev (child block z s i new))
      else constant (!s)
    binary s work (input i a)
  else
    let m := key hash c i
    binary m.1 (parity (rest all hash c i) (twist (r (!m.1) m) a)) (input i a)

def roundAt (p : Plan I C U V) (src : List (Op I)) (all : List I)
    (msgs : List (Report k)) (hash : Bool → I → Fin k) (block : I → A) : Action (Key A C k) I :=
  fun z prev => both msgs fun x y =>
    replicateNet src (mark p all hash block z prev (fun v => if v then x else y))

theorem round_ok (p : Plan I C U V) (src : List (Op I)) (all : List I)
    (msgs : List (Report k)) (hash : Bool → I → Fin k) (block : I → A) :
    Follows (roundAt p src all msgs hash block) (visit p src all msgs hash block) := by
  intro s f q h z
  apply both_ok
  intro x y
  apply replicateNet_ok
  intro i a
  unfold mark literal
  dsimp only
  split
  · apply binary_ok _ _ (input_ok i a)
    split
    · exact move_ok _ _ _ _ fun c => h _
    · exact constant_ok _
  · exact binary_ok _ (parity_ok _ _) (input_ok _ _)

variable [DecidableEq C] [Fintype A]

def sectionCode (p : Plan I C U V) (src : List (Op I)) (all : List I)
    (msgs : List (Report k)) (keys : List (Key A C k))
    (hash : Bool → I → Fin k) (block : I → A) : Gen I :=
  readRoot keys (roundAt p src all msgs hash block) (2*k+1) (initial p A k)

theorem section_ok (p : Plan I C U V) (src : List (Op I)) (all : List I)
    (msgs : List (Report k)) (keys : List (Key A C k))
    (hash : Bool → I → Fin k) (block : I → A) (full : ∀ t, t ∈ keys) :
    Makes s (sectionCode p src all msgs keys hash block) (fixed p src all msgs keys hash block) :=
  root_ok keys (2*k) (full _) (round_ok p src all msgs hash block)

end

def assemble [DecidableEq C] (sc : Schedule n k b) (p : Plan (Fin n) C U V)
    (cs : List C) (src : List (Op (Fin n))) : Gen (Fin n) :=
  let keys := states cs p.start (Packing.blockLimit k b) k
  both sc.hashes fun f g => many false
    (fun part => sectionCode p src (List.finRange n) (reports k) keys
      (fun v => if v then f else g) part) (sc.parts f)

theorem assemble_ok [DecidableEq C] (sc : Schedule n k b) (p : Plan (Fin n) C U V)
    (cs : List C) (src : List (Op (Fin n))) (full : ∀ t, t ∈ cs) (s : Mem (Fin n)) :
    Makes s (assemble sc p cs src) (synth sc p cs src) :=
  both_ok _ fun _ _ => many_ok _ _ fun _ => section_ok _ _ _ _ _ _ _
    (states_full _ _ _ full)

#print axioms root_ok
#print axioms assemble_ok

end Hazard.Build.Direct
