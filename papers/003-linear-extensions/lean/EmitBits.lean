import EmitBound
import Normalize

/-!
Physical serialization for explicit variable identifiers Fin v.
Rows end with a zero. A name starts with a one, then two tag bits, one
entry bit and a unary index (index many ones followed by a zero).
The final two singleton rows give the marked maximal vertices in order.
-/
namespace Study003.Emit.Stream
variable {ι : Type}

/-- Decoding the word stream does not discard empty or repeated rows. -/
def unpack : List (Token ι) → Study003.Graph.Rows (Name ι)
  | [] => []
  | none :: ts => [] :: unpack ts
  | some a :: ts =>
    match unpack ts with
    | [] => [[a]]
    | r :: rs => (a :: r) :: rs

theorem unpack_pack (rs : Study003.Graph.Rows (Name ι)) : unpack (pack rs) = rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [pack]
    induction r with
    | nil => simp [unpack,ih]
    | cons a r hr =>
      rw [List.map_cons,List.cons_append,unpack,hr]

def readOutput (ts : List (Token ι)) : Option (Output ι) :=
  match (unpack ts).reverse with
  | [b] :: [a] :: rs => some ⟨a,b,rs.reverse⟩
  | _ => none

theorem read_render (o : Output ι) : readOutput (render o) = some o := by
  simp [readOutput,render,unpack_pack]

namespace Bits
variable {v : ℕ}

def address : Tag (Fin v) → Bool × Bool × ℕ
  | .var i => (false,false,i.val)
  | .aux k => (false,true,k)
  | .path k => (true,false,k)
  | .cut k => (true,true,k)

def unary : ℕ → List Bool
  | 0 => [false]
  | k+1 => true :: unary k

def code : Token (Fin v) → List Bool
  | none => [false]
  | some (t,b) =>
    let (a,c,k) := address t
    true :: a :: c :: b :: unary k

def encode (ts : List (Token (Fin v))) : List Bool := ts.flatMap code

def readNat : List Bool → ℕ × List Bool
  | [] => (0,[])
  | false :: xs => (0,xs)
  | true :: xs => let (k,rest) := readNat xs; (k+1,rest)

theorem read_unary (k : ℕ) (xs : List Bool) : readNat (unary k ++ xs) = (k,xs) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [unary,List.cons_append,readNat,ih]

def decodeTag (v : ℕ) : Bool → Bool → ℕ → Option (Tag (Fin v))
  | false,false,k => if h : k < v then some (.var ⟨k,h⟩) else none
  | false,true,k => some (.aux k)
  | true,false,k => some (.path k)
  | true,true,k => some (.cut k)

def nextToken (v : ℕ) : List Bool → Option (Token (Fin v) × List Bool)
  | false :: xs => some (none,xs)
  | true :: a :: c :: b :: xs =>
    let (k,rest) := readNat xs
    (decodeTag v a c k).map (fun t => (some (t,b),rest))
  | _ => none

theorem next_code (t : Token (Fin v)) (xs : List Bool) :
    nextToken v (code t ++ xs) = some (t,xs) := by
  rcases t with _|⟨t,b⟩
  · rfl
  cases t <;> simp [code,address,nextToken,read_unary,decodeTag]

def decode (v : ℕ) : ℕ → List Bool → List (Token (Fin v))
  | 0,_ => []
  | k+1,xs =>
    match nextToken v xs with
    | none => []
    | some (a,rest) => a :: decode v k rest

theorem decode_encode (ts : List (Token (Fin v))) (k : ℕ) (h : ts.length ≤ k) :
    decode v k (encode ts) = ts := by
  induction ts generalizing k with
  | nil => cases k <;> rfl
  | cons t ts ih =>
    cases k with
    | zero => simp at h
    | succ k =>
      rw [decode, encode, List.flatMap_cons, next_code]
      exact congrArg (List.cons t) (ih k (Nat.le_of_succ_le_succ h))

/-- The second transducer writes one bit per transition. Its only variable
loop, apart from following the input list, consumes one unary successor. -/
inductive Printer (v : ℕ) where
  | words (ts : List (Token (Fin v)))
  | header (a c b : Bool) (k : ℕ) (ts : List (Token (Fin v)))
  | second (c b : Bool) (k : ℕ) (ts : List (Token (Fin v)))
  | side (b : Bool) (k : ℕ) (ts : List (Token (Fin v)))
  | digits (k : ℕ) (ts : List (Token (Fin v)))
  | halt

def tick : Printer v → Option Bool × Printer v
  | .words [] => (none,.halt)
  | .words (none :: ts) => (some false,.words ts)
  | .words (some (t,b) :: ts) =>
    let (a,c,k) := address t
    (some true,.header a c b k ts)
  | .header a c b k ts => (some a,.second c b k ts)
  | .second c b k ts => (some c,.side b k ts)
  | .side b k ts => (some b,.digits k ts)
  | .digits 0 ts => (some false,.words ts)
  | .digits (k+1) ts => (some true,.digits k ts)
  | .halt => (none,.halt)

def run : ℕ → Printer v → List Bool × Printer v
  | 0,q => ([],q)
  | n+1,q =>
    let (b,t) := tick q
    let r := run n t
    (b.toList ++ r.1,r.2)

private theorem run_digits (ts : List (Token (Fin v))) (n k : ℕ) :
    run ((unary k).length + n) (.digits k ts) =
      (unary k ++ (run n (.words ts)).1, (run n (.words ts)).2) := by
  induction k with
  | zero => rw [unary,List.length_cons,Nat.succ_add,run,tick]; simp
  | succ k ih =>
    rw [unary,List.length_cons,Nat.succ_add,run,tick]
    simp only [ih,Option.toList_some,List.singleton_append,List.cons_append,List.nil_append]

private theorem run_word (t : Token (Fin v)) (ts : List (Token (Fin v))) (n : ℕ) :
    run ((code t).length + n) (.words (t :: ts)) =
      (code t ++ (run n (.words ts)).1, (run n (.words ts)).2) := by
  rcases t with _|⟨t,b⟩
  · rw [code,List.length_cons,Nat.succ_add,run,tick]; simp
  · cases t <;> simp only [code,address,List.length_cons,Nat.succ_add,run,tick,
      run_digits,Option.toList_some,List.singleton_append,List.cons_append,List.nil_append]

theorem print_exact (ts : List (Token (Fin v))) :
    run ((encode ts).length + 1) (.words ts) = (encode ts,.halt) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change run ((code t ++ encode ts).length + 1) (.words (t :: ts)) = (code t ++ encode ts,.halt)
    rw [List.length_append,Nat.add_assoc,run_word,ih]

theorem print_more (ts : List (Token (Fin v))) (m : ℕ) :
    run ((encode ts).length + 1 + m) (.words ts) = (encode ts,.halt) := by
  induction ts with
  | nil =>
    have hh : run m (Printer.halt (v := v)) = ([],Printer.halt) := by
      induction m with
      | zero => rfl
      | succ m ih => rw [run,tick]; simp [ih]
    change run (1+m) (Printer.words (v := v) []) = ([],Printer.halt)
    rw [Nat.add_comm, run,tick]
    simp [hh]
  | cons t ts ih =>
    change run ((code t ++ encode ts).length + 1 + m) (.words (t :: ts)) =
      (code t ++ encode ts,.halt)
    rw [List.length_append, Nat.add_assoc, Nat.add_assoc, run_word, ← Nat.add_assoc, ih]

theorem print_within (ts : List (Token (Fin v))) (n : ℕ) (h : (encode ts).length + 1 ≤ n) :
    run n (.words ts) = (encode ts,.halt) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  exact print_more ts m

private theorem unary_len (k : ℕ) : (unary k).length = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [unary,List.length_cons,ih]

theorem drive_length (s : ι) (xs : List (Row ι)) (n : ℕ) (q : State ι) :
    (drive s xs n q).1.length ≤ n := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    have h := ih (Stream.tick s xs q).2
    rw [drive]
    cases he : (Stream.tick s xs q).1 <;> simp only [he,Option.toList_some,Option.toList_none,
      List.length_append,List.length_nil,List.length_cons] <;> omega

theorem words_limit (s : ι) (xs : List (Row ι)) :
    (output s xs).length ≤ 35 + 1544 * xs.length := by
  rw [output,budget_eq]
  exact drive_length ..

def width (v n : ℕ) : ℕ := v + 18*n + 6

open Study003.Graph.Alloc (U graph Z schedule_size)
open Study003.Link (Block)

private theorem wire_limit (bs : List (Block (Fin v))) (u : U bs) :
    (code (some (wire bs u))).length ≤ width v bs.length := by
  obtain ⟨ha,hp,_⟩ := schedule_size bs
  rcases u with (⟨i|i|i,b⟩|⟨i,b⟩) <;>
    simp only [wire,code,address,List.length_cons,unary_len,width] <;> omega

private theorem pack_limit (bs : List (Block (Fin v))) (rs : Study003.Graph.Rows (U bs)) :
    ∀ t ∈ pack (rename (wire bs) rs), (code t).length ≤ width v bs.length := by
  induction rs with
  | nil => simp [pack,rename]
  | cons r rs ih =>
    change ∀ t ∈ pack (((r.map (wire bs))) :: rename (wire bs) rs), _
    rw [pack,List.forall_mem_append,List.forall_mem_cons]
    refine ⟨?_,?_,ih⟩
    · intro t h
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
      exact wire_limit bs u
    · simp [code,width]

/-- Every input shape is the erasure of a mathematical row. The real
coordinates in this lemma occur only in the proof. -/
private noncomputable def restore : Row ι → Block ι
  | .one x => ⟨0,0,.one Study003.Link.samplePair x⟩
  | .two x y => ⟨0,0,.two Study003.Link.samplePair Study003.Link.samplePair x y⟩
  | .three x y z => ⟨0,0,.three Study003.Link.samplePair Study003.Link.samplePair
    Study003.Link.samplePair Study003.Link.samplePair x y z⟩

private theorem from_rows (xs : List (Row ι)) : ∃ bs : List (Block ι), bs.map erase = xs := by
  refine ⟨xs.map restore,?_⟩
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,List.map_cons,ih]; cases x <;> rfl

theorem token_limit (s : Fin v) (xs : List (Row (Fin v))) :
    ∀ t ∈ output s xs, (code t).length ≤ width v xs.length := by
  obtain ⟨bs,rfl⟩ := from_rows xs
  rw [serialized,List.length_map]
  intro t ht
  apply pack_limit bs (graph bs s ++ [[Z bs false],[Z bs true]]) t
  rw [rename_append]
  exact ht

private theorem concat_limit (ts : List (Token (Fin v))) (w : ℕ)
    (h : ∀ t ∈ ts, (code t).length ≤ w) :
    (encode ts).length ≤ w * ts.length := by
  induction ts with
  | nil => simp [encode]
  | cons t ts ih =>
    obtain ⟨ht,hr⟩ := List.forall_mem_cons.mp h
    change (code t ++ encode ts).length ≤ _
    rw [List.length_append,List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact Nat.add_le_add (ih hr) ht

/-- Each address consumes at most width bits, including the tag and bit.
The final extra transition enters halt. -/
def bitBudget (v n : ℕ) := width v n * (35 + 1544*n) + 1

theorem encode_limit (s : Fin v) (xs : List (Row (Fin v))) :
    (encode (output s xs)).length + 1 ≤ bitBudget v xs.length :=
  Nat.add_le_add_right ((concat_limit _ _ (token_limit s xs)).trans
    (Nat.mul_le_mul_left _ (words_limit s xs))) _

/-- A tail-recursive interpreter for a single-bit or single-word output tape.
The two instantiations below use just the fixed transition tables above.
The result is accumulated in reverse order and reversed once at the end. -/
private def replay {σ α : Type} (step : σ → Option α × σ) (done : σ → Bool) :
    ℕ → σ → List α → List α
  | 0,_,out => out.reverse
  | n+1,q,out =>
    if done q then out.reverse else
    let r := step q
    replay step done n r.2 (r.1.toList ++ out)

private def emitted : State ι → Bool
  | .stop => true
  | _ => false

private def printed : Printer v → Bool
  | .halt => true
  | _ => false

private theorem replay_words (s : ι) (xs : List (Row ι)) (n : ℕ) (q : State ι)
    (out : List (Token ι)) :
    replay (Stream.tick s xs) emitted n q out = out.reverse ++ (drive s xs n q).1 := by
  induction n generalizing q out with
  | zero => simp [drive,replay]
  | succ n ih =>
    rw [replay]
    split
    · rename_i h
      have he : q = .stop := by cases q <;> simp_all only [emitted, Bool.false_eq_true]
      subst q
      have hh := stopped s xs (n+1)
      unfold Runs at hh
      simp only [hh,List.append_nil]
    · rw [ih,drive,List.reverse_append,List.append_assoc]
      cases he : (Stream.tick s xs q).1 <;> simp

private theorem replay_bits (n : ℕ) (q : Printer v) (out : List Bool) :
    replay tick printed n q out = out.reverse ++ (run n q).1 := by
  induction n generalizing q out with
  | zero => simp [run,replay]
  | succ n ih =>
    rw [replay]
    split
    · rename_i h
      have he : q = .halt := by cases q <;> simp_all only [printed, Bool.false_eq_true]
      subst q
      have hh : run n (Printer.halt (v := v)) = ([],Printer.halt) := by
        clear ih
        induction n with
        | zero => rfl
        | succ n he => rw [run,tick]; simp [he]
      rw [run,tick]
      simp [hh]
    · rw [ih,run,List.reverse_append,List.append_assoc]
      cases he : (tick q).1 <;> simp [he]

def fastOutput (s : ι) (xs : List (Row ι)) : List (Token ι) :=
  replay (Stream.tick s xs) emitted (35+1544*xs.length) .start []

theorem fastOutput_eq (s : ι) (xs : List (Row ι)) :
    fastOutput s xs = output s xs := by
  rw [fastOutput,replay_words,output,budget_eq]
  rfl

def serialize (s : Fin v) (xs : List (Row (Fin v))) : List Bool :=
  replay tick printed (bitBudget v xs.length) (.words (fastOutput s xs)) []

theorem serialize_eq (s : Fin v) (xs : List (Row (Fin v))) :
    serialize s xs = encode (output s xs) := by
  rw [serialize,fastOutput_eq,replay_bits,print_within _ _ (encode_limit s xs)]
  rfl

theorem recover (s : Fin v) (xs : List (Row (Fin v))) :
    readOutput (decode v (35 + 1544*xs.length) (serialize s xs)) = some (emit s xs) := by
  rw [serialize_eq,decode_encode _ _ (words_limit s xs),output_eq,read_render]

theorem serialize_limit (s : Fin v) (xs : List (Row (Fin v))) :
    (serialize s xs).length + 1 ≤ bitBudget v xs.length := by
  rw [serialize_eq]
  exact encode_limit s xs

theorem total_limit (v n : ℕ) :
    (35 + 1544*n) + bitBudget v n ≤ 33000*(v+n+1)^2 := by
  unfold bitBudget width
  nlinarith [Nat.zero_le (v*n),Nat.zero_le (n*n),Nat.zero_le (v*v)]

theorem words_le_bits (ts : List (Token (Fin v))) : ts.length ≤ (encode ts).length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have h : 1 ≤ (code t).length := by
      rcases t with _|⟨t,b⟩
      · exact le_rfl
      cases t <;> simp [code,address]
    change (t :: ts).length ≤ (code t ++ encode ts).length
    rw [List.length_cons,List.length_append]
    omega

/-- No row count is needed to decode the result. The public parameter v
supplies only a bound on external variable indices. -/
def read (v : ℕ) (bs : List Bool) : Option (Output (Fin v)) :=
  readOutput (decode v bs.length bs)

theorem read_serialize (s : Fin v) (xs : List (Row (Fin v))) :
    read v (serialize s xs) = some (emit s xs) := by
  rw [read,serialize_eq,decode_encode _ _ (words_le_bits _),output_eq,read_render]

theorem read_graph (bs : List (Block (Fin v))) (s : Fin v) :
    read v (serialize s (bs.map erase)) =
      some ⟨wire bs (Z bs false),wire bs (Z bs true),rename (wire bs) (graph bs s)⟩ := by
  rw [read_serialize,emit_exact]

/-- The two consecutive runs can stop as soon as the appropriate terminal
state is reached. The time bound need not be calculated by either machine. -/
theorem stages (s : Fin v) (xs : List (Row (Fin v))) :
    ∃ k m : ℕ,
      drive s xs k .start = (output s xs,.stop) ∧
      run m (.words (output s xs)) = (serialize s xs,.halt) ∧
      read v (serialize s xs) = some (emit s xs) ∧
      k+m ≤ (35 + 1544*xs.length) + bitBudget v xs.length := by
  refine ⟨cycles s xs, (encode (output s xs)).length + 1, ?_, ?_, read_serialize s xs, ?_⟩
  · rw [output_eq]
    exact exact_run s xs
  · rw [serialize_eq]
    exact print_exact _
  · have h := cycles_le s xs
    rw [budget_eq] at h
    exact Nat.add_le_add h (encode_limit s xs)

open Study003.Compiler (Normal counts literal_size vars)

theorem normal_names (bs : List (Block (Fin v))) (hn : Normal bs) :
    v ≤ 3 * bs.length := by
  letI : DecidableEq (Fin v) := fun _ _ => Classical.propDecidable _
  have hh : (∑ _ : Fin v, 1) ≤ ∑ j : Fin v, ((bs.flatMap vars).count j : ℕ) :=
    Finset.sum_le_sum (fun j _ => (hn j).1)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at hh
  exact hh.trans ((counts _).le.trans (literal_size bs))

theorem normal_limit (bs : List (Block (Fin v))) (hn : Normal bs) :
    (35 + 1544*bs.length) + bitBudget v bs.length ≤ 33000*(bs.length+1)^2 := by
  have h := Nat.mul_le_mul_right (35+1544*bs.length) (normal_names bs hn)
  unfold bitBudget width
  nlinarith [Nat.zero_le (bs.length*bs.length)]

#print axioms Study003.Emit.Stream.Bits.read_graph
#print axioms Study003.Emit.Stream.Bits.stages
#print axioms Study003.Emit.Stream.Bits.total_limit
#print axioms Study003.Emit.Stream.Bits.normal_limit

end Bits
end Study003.Emit.Stream
