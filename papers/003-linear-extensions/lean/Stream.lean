import Emission

/-!
A deterministic register transducer for the output graph. The input cursor
runs left to right twice. The sign name and the head of the input are held
in read-only registers. Counter operations are successors by fixed constants.
The program never tests or evaluates an input name.

A token is one upper name or an end-of-row separator. The last two rows
are singleton endpoint records, after all lower vertices. The optional
outer result of 'tick' separates a silent instruction from an emitted token.
-/

namespace Study003.Emit.Stream
open Study003.Graph (Rows links)
variable {ι : Type}

abbrev Token (ι : Type) := Option (Name ι)

def pack : Rows (Name ι) → List (Token ι)
  | [] => []
  | xs :: rs => xs.map some ++ none :: pack rs

def render (o : Output ι) : List (Token ι) :=
  pack (o.rows ++ [[o.first],[o.second]])

theorem pack_append (xs ys : Rows (Name ι)) : pack (xs ++ ys) = pack xs ++ pack ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,pack,ih,List.append_assoc]

inductive Phase where
  | links
  | literals

def advance : Phase → ℕ → Ticket ι → ℕ
  | .links,p,t => p + t.steps
  | .literals,p,_ => p

def chunk : Phase → ℕ → Ticket ι → Rows (Name ι)
  | .links,p,t => t.linkRows p
  | .literals,_,t => t.literalRows

def first : Rows (Name ι) := [[(.path 0,true)]]
def last (s : ι) (p : ℕ) : Rows (Name ι) := links (track p) (track (p+1)) (input s) .D
def ends (p : ℕ) : Rows (Name ι) := [[(.path p,false)],[(.path p,true)]]

/-- Each row dispatch builds at most seven fixed-size tickets. Each
ticket has one of four shapes. The link or literal template uses at most
eighteen rows of four names each. The two output cursors traverse them
one name at a time. -/
inductive State (ι : Type) where
  | start
  | scan (d : Phase) (rest : List (Row ι)) (j a p : ℕ)
  | batch (d : Phase) (rest : List (Row ι)) (j a p : ℕ) (tickets : List (Ticket ι))
  | rows (rs : Rows (Name ι)) (resume : State ι)
  | names (xs : List (Name ι)) (resume : State ι)
  | stop

def after (s : ι) (xs : List (Row ι)) : Phase → ℕ → State ι
  | .links,p => .rows (last s p) (.scan .literals xs 0 0 (p+1))
  | .literals,p => .rows (ends p) .stop

/-- All branch templates are fixed, independent of input length. Even the
longest left operand of an append inside a link template has fixed size.
There is no callback, search, variable-width append or enumeration here. -/
def tick (s : ι) (xs : List (Row ι)) : State ι → Option (Token ι) × State ι
  | .start => (none,.rows first (.scan .links xs 0 0 0))
  | .scan d [] _ _ p => (none,after s xs d p)
  | .scan d (x :: rest) j a p => (none,.batch d rest (j+1) (a+x.used) p (x.expand j a))
  | .batch d rest j a p [] => (none,.scan d rest j a p)
  | .batch d rest j a p (t :: ts) =>
    (none,.rows (chunk d p t) (.batch d rest j a (advance d p t) ts))
  | .rows [] k => (none,k)
  | .rows (x :: rs) k => (none,.names x (.rows rs k))
  | .names [] k => (some none,k)
  | .names (x :: rest) k => (some (some x),.names rest k)
  | .stop => (none,.stop)

def drive (s : ι) (xs : List (Row ι)) :
    ℕ → State ι → List (Token ι) × State ι
  | 0,q => ([],q)
  | n+1,q =>
    let a := tick s xs q
    let r := drive s xs n a.2
    (a.1.toList ++ r.1,r.2)

def Runs (s : ι) (xs : List (Row ι)) (n : ℕ) (q k : State ι) (out : List (Token ι)) : Prop :=
  drive s xs n q = (out,k)

theorem drive_add (s : ι) (xs : List (Row ι)) (n m : ℕ) (q : State ι) :
    drive s xs (n+m) q =
      let a := drive s xs n q
      let b := drive s xs m a.2
      (a.1 ++ b.1,b.2) := by
  induction n generalizing q with
  | zero => simp [drive]
  | succ n ih =>
    rw [Nat.succ_add,drive,ih]
    simp only [drive,List.append_assoc]

theorem Runs.join {s : ι} {xs : List (Row ι)} {n m : ℕ} {a b c : State ι}
    {u v : List (Token ι)} (h : Runs s xs n a b u) (k : Runs s xs m b c v) :
    Runs s xs (n+m) a c (u ++ v) := by
  unfold Runs at *
  rw [drive_add,h]
  simp only [k]

theorem Runs.silent {s : ι} {xs : List (Row ι)} {n : ℕ} {a b c : State ι}
    {u : List (Token ι)} (h : Runs s xs n b c u) (e : tick s xs a = (none,b)) :
    Runs s xs (n+1) a c u := by
  unfold Runs at *
  rw [drive,e]
  simp [h]

theorem run_names (s : ι) (xs : List (Row ι)) (ns : List (Name ι)) (k : State ι) :
    Runs s xs (ns.length + 1) (.names ns k) k (ns.map some ++ [none]) := by
  unfold Runs
  induction ns with
  | nil => rfl
  | cons x ns ih =>
    rw [List.length_cons,drive]
    simp only [tick,ih,List.map_cons,List.cons_append]
    rfl

def writeCost {α : Type} (rs : Rows α) : ℕ := 1 + 2 * rs.length + rs.flatten.length

theorem run_rows (s : ι) (xs : List (Row ι)) (rs : Rows (Name ι)) (k : State ι) :
    Runs s xs (writeCost rs) (.rows rs k) k (pack rs) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have h := (run_names s xs r (.rows rs k)).join ih
    have e : writeCost (r :: rs) = (r.length+1 + writeCost rs) + 1 := by
      simp only [writeCost,List.length_cons,List.flatten_cons,List.length_append]
      omega
    rw [e,pack]
    simpa only [List.append_assoc,List.singleton_append] using
      h.silent (a := .rows (r :: rs) k) rfl

def cursor (d : Phase) : ℕ → List (Ticket ι) → ℕ
  | p,[] => p
  | p,t :: ts => cursor d (advance d p t) ts

def packets (d : Phase) : ℕ → List (Ticket ι) → Rows (Name ι)
  | _,[] => []
  | p,t :: ts => chunk d p t ++ packets d (advance d p t) ts

def cost (d : Phase) : ℕ → List (Ticket ι) → ℕ
  | _,[] => 0
  | p,t :: ts => 1 + writeCost (chunk d p t) + cost d (advance d p t) ts

theorem run_batch (s : ι) (xs : List (Row ι)) (d : Phase) (rest : List (Row ι))
    (j a p : ℕ) (ts : List (Ticket ι)) :
    Runs s xs (cost d p ts + 1) (.batch d rest j a p ts)
      (.scan d rest j a (cursor d p ts)) (pack (packets d p ts)) := by
  induction ts generalizing p with
  | nil => rfl
  | cons t ts ih =>
    have h := (run_rows s xs (chunk d p t) _).join (ih (advance d p t))
    rw [packets,pack_append,cursor,cost]
    rw [show 1 + writeCost (chunk d p t) + cost d (advance d p t) ts + 1 =
      writeCost (chunk d p t) + (cost d (advance d p t) ts + 1) + 1 by omega]
    exact h.silent rfl

theorem split_packets (d : Phase) (p : ℕ) (u v : List (Ticket ι)) :
    cursor d p (u ++ v) = cursor d (cursor d p u) v ∧
    packets d p (u ++ v) = packets d p u ++ packets d (cursor d p u) v ∧
    cost d p (u ++ v) = cost d p u + cost d (cursor d p u) v := by
  induction u generalizing p with
  | nil => simp [cursor,packets,cost]
  | cons t ts ih =>
    obtain ⟨hc,hp,ht⟩ := ih (advance d p t)
    simp only [List.cons_append,cursor,packets,cost,hc,hp,ht,List.append_assoc,
      Nat.add_assoc,and_self]

theorem run_scan (s : ι) (xs : List (Row ι)) (d : Phase) (rest : List (Row ι)) (j a p : ℕ) :
    Runs s xs (2 * rest.length + cost d p (plan j a rest) + 1)
      (.scan d rest j a p) (after s xs d (cursor d p (plan j a rest)))
      (pack (packets d p (plan j a rest))) := by
  induction rest generalizing j a p with
  | nil => rfl
  | cons x rest ih =>
    let k := cursor d p (x.expand j a)
    have h := (run_batch s xs d rest (j+1) (a+x.used) p (x.expand j a)).join
      (ih (j+1) (a+x.used) k)
    obtain ⟨hc,hp,ht⟩ := split_packets d p (x.expand j a) (plan (j+1) (a+x.used) rest)
    rw [plan,hc,hp,ht,pack_append,List.length_cons]
    rw [show 2 * (rest.length+1) +
        (cost d p (x.expand j a) + cost d k (plan (j+1) (a+x.used) rest)) + 1 =
        cost d p (x.expand j a) + 1 +
          (2 * rest.length + cost d k (plan (j+1) (a+x.used) rest) + 1) + 1 by omega]
    exact h.silent rfl

theorem path_packets (p : ℕ) (ts : List (Ticket ι)) (s : ι) :
    packets .links p ts ++ last s (cursor .links p ts) = pathPart s p ts ∧
    cursor .links p ts + 1 = lastIndex p ts := by
  induction ts generalizing p with
  | nil => exact ⟨rfl,rfl⟩
  | cons t ts ih =>
    obtain ⟨h,he⟩ := ih (p+t.steps)
    simp only [packets,chunk,advance,cursor,List.append_assoc,h,pathPart,lastIndex,he,and_self]

theorem lit_packets (p : ℕ) (ts : List (Ticket ι)) :
    packets .literals p ts = ts.flatMap Ticket.literalRows ∧ cursor .literals p ts = p := by
  induction ts with
  | nil => exact ⟨rfl,rfl⟩
  | cons t ts ih =>
    simp only [packets,cursor,advance,chunk,ih.1,ih.2,List.flatMap_cons,and_self]

/-- Every cycle of the actual interpreter is included. This count is used
for the proof, and is not recomputed to determine the runtime budget. -/
def cycles (s : ι) (xs : List (Row ι)) : ℕ :=
  let ts := plan 0 0 xs
  let p := cursor .links 0 ts
  1 + writeCost (first (ι := ι)) + (2 * xs.length + cost .links 0 ts + 1) +
    writeCost (last s p) + (2 * xs.length + cost .literals (p+1) ts + 1) +
    writeCost (ends (ι := ι) (p+1))

theorem exact_run (s : ι) (xs : List (Row ι)) :
    Runs s xs (cycles s xs) .start .stop (render (emit s xs)) := by
  let ts := plan 0 0 xs
  let p := cursor .links 0 ts
  have ha := (run_rows s xs first (.scan .links xs 0 0 0)).silent (a := .start) rfl
  have hb := ha.join (run_scan s xs .links xs 0 0 0)
  have hc := hb.join (run_rows s xs (last s p) (.scan .literals xs 0 0 (p+1)))
  have hd := hc.join (run_scan s xs .literals xs 0 0 (p+1))
  have he := hd.join (run_rows s xs (ends (cursor .literals (p+1) ts)) .stop)
  obtain ⟨hp,hl⟩ := path_packets 0 ts s
  obtain ⟨hu,hv⟩ := lit_packets (p+1) ts
  change packets .links 0 ts ++ last s p = pathPart s 0 ts at hp
  change p+1 = lastIndex 0 ts at hl
  change packets .literals (p+1) ts = ts.flatMap Ticket.literalRows at hu
  change cursor .literals (p+1) ts = p+1 at hv
  change Runs _ _ (_ + writeCost (ends (ι := ι) (cursor .literals (p+1) ts))) _ _
    ((((pack first ++ pack (packets .links 0 ts)) ++ pack (last s p)) ++
      pack (packets .literals (p+1) ts)) ++ pack (ends (cursor .literals (p+1) ts))) at he
  rw [hv,hu,List.append_assoc (pack first) (pack (packets .links 0 ts)), ← pack_append, hp] at he
  change Runs s xs (cycles s xs) .start .stop
    (pack ((first ++ pathPart s 0 ts ++ ts.flatMap Ticket.literalRows) ++ ends (lastIndex 0 ts)))
  rw [← hl, pack_append, pack_append, pack_append]
  unfold cycles
  simp only [Nat.add_comm 1 (writeCost (first (ι := ι)))]
  exact he

#print axioms Study003.Emit.Stream.exact_run

end Study003.Emit.Stream
