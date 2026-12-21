import BitInput
namespace PriceTime.Binary
open Finset
set_option maxHeartbeats 480000
set_option maxRecDepth 4096

/-- Self-delimiting binary output. After the sign, each data bit is
    preceded by a one. A zero in a tag position ends this integer. -/
def tags : Word → Word
 | [] => [false]
 | b::t => true::b::tags t
def frame (z : ℤ) := decide (z < 0) :: tags (encode z.natAbs)
def readTags : Word → Word × Word
 | true::b::w =>
    let p := readTags w
    (b::p.1,p.2)
 | _::w => ([],w)
 | [] => ([],[])
def readInt : Word → ℤ × Word
 | [] => (0,[])
 | s::w =>
    let p := readTags w
    let a : ℤ := value p.1
    (if s then -a else a,p.2)
lemma tags_len (x : Word) : (tags x).length = 2*x.length+1 := by
  induction x <;> simp [tags, *]; omega
lemma tags_ok (x rest : Word) : readTags (tags x ++ rest) = (x,rest) := by
  induction x <;> simp [tags,readTags, *]
lemma frame_ok (z : ℤ) (rest : Word) : readInt (frame z ++ rest) = (z,rest) := by
  simp only [frame,List.cons_append,readInt,tags_ok,value_encode]
  simp only [decide_eq_true_eq]; split <;> congr 1 <;> omega

/-- Two borrow passes suffice. One comparison selects the sign
    and the nonnegative magnitude, treating ties as positive zero. -/
def send (x y : Word) : Word :=
  let d := diff x y
  d.2 :: tags (if d.2 then (diff y x).1 else d.1)
lemma send_ok (x y : ℕ) : send (encode x) (encode y) = frame ((x:ℤ)-y) := by
  simp only [send,diff_ok,frame,decide_eq_true_eq]
  have e : ((x:ℤ)-y < 0) ↔ x < y := by omega
  by_cases g : x < y
  · have a : ((x:ℤ)-y).natAbs = y-x := by omega
    simp [e,g,a]
  · have a : ((x:ℤ)-y).natAbs = x-y := by omega
    simp [e,g,a]
def sendCost (x y : Word) := 2*scan x y + (send x y).length + 1
lemma send_bill {x y N : ℕ} (a : width x ≤ N) (b : width y ≤ N) :
    sendCost (encode x) (encode y) ≤ 8*(N+1) := by
  have t := (length_le x).trans a
  have s := (length_le y).trans b
  have l := (length_le (x-y)).trans ((wmono (Nat.sub_le ..)).trans a)
  have r := (length_le (y-x)).trans ((wmono (Nat.sub_le ..)).trans b)
  simp only [sendCost,scan,send,diff_ok,List.length_cons,tags_len]
  split <;> omega
def stream (f : ℕ → ℤ) : ℕ → Word
 | 0 => []
 | j+1 => stream f j ++ frame (f j)
def body (z : List ℤ) := z.flatMap frame
def parseMany : ℕ → Word → List ℤ × Word
 | 0,w => ([],w)
 | k+1,w =>
    let p := readInt w
    let r := parseMany k p.2
    (p.1::r.1,r.2)
lemma many_ok (z : List ℤ) (rest : Word) : parseMany z.length (body z ++ rest) = (z,rest) := by
  induction z with
  | nil => rfl
  | cons a t ih => simp only [List.length_cons,body,List.flatMap_cons,List.append_assoc,
      parseMany,frame_ok]; exact congrArg (fun p : List ℤ × Word => (a::p.1,p.2)) ih
lemma stream_eq (f : ℕ → ℤ) (k : ℕ) : stream f k = body ((List.range k).map f) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [stream,ih,body,List.range_succ]
lemma stream_ok (f : ℕ → ℤ) (k : ℕ) : parseMany k (stream f k) = ((List.range k).map f,[]) := by
  rw [stream_eq]; simpa using many_ok ((List.range k).map f) []
end PriceTime.Binary
