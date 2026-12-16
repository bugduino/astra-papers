import GateNumber

/-! A record uses three tag bits and two address fields. There is one
field for an input number or a NOT operand, two for a binary gate.
Unused bits are zero. -/
namespace Hazard.Build.Direct.Flat.Format
open Emit

structure Record where
  a : Bool
  b : Bool
  v : Bool
  x : ℕ
  y : ℕ

variable {n : ℕ}

def fields : Op (Fin n) → Record
  | .con v => ⟨false,false,v,0,0⟩
  | .inp i => ⟨false,true,false,i.val,0⟩
  | .neg i => ⟨true,false,false,i,0⟩
  | .gate v i j => ⟨true,true,v,i,j⟩

def opOf (n : ℕ) : Record → Option (Op (Fin n))
  | ⟨false,false,v,_,_⟩ => some (.con v)
  | ⟨false,true,_,i,_⟩ => if h : i < n then some (.inp ⟨i,h⟩) else none
  | ⟨true,false,_,i,_⟩ => some (.neg i)
  | ⟨true,true,v,i,j⟩ => some (.gate v i j)

theorem parse_fields (op : Op (Fin n)) : opOf n (fields op) = some op := by
  cases op with
  | inp i => simp [fields,opOf,i.isLt]
  | _ => rfl

theorem limits (op : Op (Fin n)) (m : ℕ) (h : op.readyAt m) :
    (fields op).x ≤ n+m ∧ (fields op).y ≤ n+m := by
  cases op <;> simp [fields,Op.readyAt] at * <;> omega

def writeLine (w : ℕ) (op : Op (Fin n)) (s : Stream) : Stream × ℕ :=
  let t := fields op
  let y := send w t.y s
  let x := send w t.x y.1
  (t.a :: t.b :: t.v :: x.1,x.2+y.2+3)

def readRecord (n w : ℕ) : Stream → Option (Op (Fin n)) × Stream
  | a::b::v::s =>
    let x := read w s
    let y := read w x.2
    (opOf n ⟨a,b,v,x.1,y.1⟩,y.2)
  | _ => (none,[])

theorem read_after (op : Op (Fin n)) (w m : ℕ) (s : Stream)
    (ready : op.readyAt m) (room : n+m < 2^w) :
    readRecord n w (writeLine w op s).1 = (some op,s) := by
  obtain ⟨hx,hy⟩ := limits op m ready
  simp only [writeLine,readRecord,received w _ _ (hx.trans_lt room),received w _ _ (hy.trans_lt room)]
  exact congrArg (fun o => (o,s)) (parse_fields op)

def wordCost (w r : ℕ) := 2*digitCost w r+3

theorem duration (w : ℕ) (op : Op (Fin n)) (s : Stream) (m r : ℕ)
    (ready : op.readyAt m) (cap : n+m ≤ r) :
    (writeLine w op s).1.length = (2*w+3)+s.length ∧
    (writeLine w op s).2 ≤ wordCost w r := by
  obtain ⟨hx,hy⟩ := limits op m ready
  have H (a : ℕ) (h : a ≤ n+m) (l : Stream) :
      (send w a l).2 ≤ digitCost w r :=
    (send_size _ _ _).2.trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (by omega)) _)
  have ha := H _ hx (send w (fields op).y s).1
  have hb := H _ hy s
  simp only [writeLine,List.length_cons, (send_size _ _ _).1,wordCost]
  constructor <;> omega

#print axioms read_after

end Hazard.Build.Direct.Flat.Format
