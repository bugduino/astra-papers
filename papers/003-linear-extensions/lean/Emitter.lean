import Raw
import GraphOrder

/-!
Executable address generation for Study 003. A name consists of a tag, an
index of that kind and a bit. The bit distinguishes entries of a pair, or
r and q for a cutoff. Identifiers of input variables are copied unchanged.
No lookup or enumeration of all variable names is needed.
-/
namespace Study003.Emit
open Study003.Graph (Rows Ports links sixRows)
open Study003.Link (Atom)
variable {ι : Type}

inductive Tag (ι : Type) where
  | var (i : ι)
  | aux (k : ℕ)
  | path (k : ℕ)
  | cut (k : ℕ)
  deriving Repr, DecidableEq

abbrev Name (ι : Type) := Tag ι × Bool

def slot (a : Tag ι) : Ports (Name ι) := fun b => (a,b)
def track (p : ℕ) : Ports (Name ι) := slot (.path p)
def input (v : ι) : Ports (Name ι) := slot (.var v)

/-- One pending item is a pair of links, or three links with a bounded clause. -/
inductive Ticket (ι : Type) where
  | entry (j : ℕ) (i : ι)
  | clause (j a : ℕ) (lits : Row ι)

def Row.atoms : Row ι → List (Atom ι)
  | .one x => [x]
  | .two x y => [x,y]
  | .three x y z => [x,y,z]

def Row.used : Row ι → ℕ
  | .one _ => 1
  | .two _ _ => 2
  | .three _ _ _ => 4

def Row.expand (j a : ℕ) : Row ι → List (Ticket ι)
  | .one x => [.entry j x.var, .clause j a (.one x)]
  | .two x y => [.entry j x.var, .entry j y.var, .clause j a (.two x y),
      .clause j (a+1) (.two x.neg y.neg)]
  | .three x y z => [.entry j x.var, .entry j y.var, .entry j z.var,
      .clause j a (.three x y z), .clause j (a+1) (.two x.neg y.neg),
      .clause j (a+2) (.two x.neg z.neg), .clause j (a+3) (.two y.neg z.neg)]

def plan : ℕ → ℕ → List (Row ι) → List (Ticket ι)
  | _,_,[] => []
  | j,a,x :: xs => x.expand j a ++ plan (j+1) (a+x.used) xs

def Ticket.steps : Ticket ι → ℕ
  | .entry _ _ => 2
  | .clause _ _ _ => 3

def Ticket.linkRows (p : ℕ) : Ticket ι → Rows (Name ι)
  | .entry j i =>
    links (track p) (track (p+1)) (input i) (.L (.cut j,false)) ++
    links (track (p+1)) (track (p+2)) (input i) (.R (.cut j,true))
  | .clause j a _ =>
    links (track p) (track (p+1)) (slot (.aux a)) (.L (.cut j,false)) ++
    links (track (p+1)) (track (p+2)) (slot (.aux a)) (.R (.cut j,true)) ++
    links (track (p+2)) (track (p+3)) (slot (.aux a)) .D

def Ticket.literalRows : Ticket ι → Rows (Name ι)
  | .entry _ _ => []
  | .clause j a l => l.atoms.flatMap fun x =>
    sixRows (slot (.aux a)) (input x.var) x.positive (.cut j,false) (.cut j,true)

def pathPart (s : ι) : ℕ → List (Ticket ι) → Rows (Name ι)
  | p, [] => links (track p) (track (p+1)) (input s) .D
  | p, t :: ts => t.linkRows p ++ pathPart s (p+t.steps) ts

def lastIndex : ℕ → List (Ticket ι) → ℕ
  | p, [] => p+1
  | p, t :: ts => lastIndex (p+t.steps) ts

structure Output (ι : Type) where
  first : Name ι
  second : Name ι
  rows : Rows (Name ι)
  deriving Repr

/-- Standalone reference implementation. The streaming implementation below
uses the same finite row templates without traversing the entire prefix. -/
def emit (s : ι) (xs : List (Row ι)) : Output ι :=
  let ts := plan 0 0 xs
  let k := lastIndex 0 ts
  ⟨(.path k,false),(.path k,true),
    [[(.path 0,true)]] ++ pathPart s 0 ts ++ ts.flatMap Ticket.literalRows⟩

end Study003.Emit
