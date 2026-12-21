import BitOps
import TimeWidth
namespace PriceTime.Binary
open Finset
set_option maxHeartbeats 480000
set_option maxRecDepth 4096


/- The program is the finite Code tree, with fixed literals stored as bit
   strings. A frame keeps a program location and a constant number of stacks
   of bits. The argument stack is shared across nested calls, with push/pop
   on entry and exit. A lookup scans to a fixed offset and restores.
   N and all clocks below are external bounds. No transition reads them. -/
abbrev Env := List Word
abbrev Engine := Env → Word → ℕ → Prop
abbrev Stepper := Word → Word → Word → ℕ → Prop
def Room (N : ℕ) (v : Env) := ∀ w ∈ v, w.length ≤ N
def Fits (N : ℕ) (w : Word) := w.length ≤ N
def slotCost (N : ℕ) := 128 * (allowance N + (N+2)^2 + 1)

/-- Loop until stack equality with the limit. The current index is on
    its own stack. Scan and restore for equality, then ripple increment.
    No unbounded counter is available to the controller. -/
inductive Sweep (N : ℕ) (f : Stepper) (bound init : Word) : Word → Word → ℕ → Prop
 | start : Sweep N f bound init [] init 0
 | next {j u v j' : Word} {m t : ℕ} :
   Sweep N f bound init j u m → j ≠ bound →
   Call N .plus j [true] j' → f j u v t →
   Sweep N f bound init j' v (m+t+1)

/-- Recursive control uses a stack of saved binary input, depth, return
    address and at most four intermediate words. Each child receives a
    freshly constructed argument stack. -/
inductive Branch (N : ℕ) (a b c d join : Engine) : Word → Word → Word → ℕ → Prop
 | leaf {s} : Branch N a b c d join [] s s 1
 | node {n l s u v w z x y r t out : Word} {ta tb tc td tj i j k m : ℕ} :
   n ≠ [] → Call N .minus n [true] l →
   a [l,s] u ta → Branch N a b c d join l u x i →
   b [x,l,s] v tb → Branch N a b c d join l v y j →
   c [l,s] w tc → Branch N a b c d join l w r k →
   d [r,l,s] z td → Branch N a b c d join l z t m →
   join [t,r,y,x,l,s] out tj →
   Branch N a b c d join n s out (ta+tb+tc+td+tj+(i+j+k+m)+1)

def powerStep (N : ℕ) (x : Word) : Stepper :=
  fun _ s v t => Call N .times s x v ∧ t=0
def searchStep (p : Engine) (v : Env) : Stepper :=
  fun j s r t => ∃ a,p (j::v) a t ∧ r = if a.isEmpty then s else j
def sumStep (N : ℕ) (p : Engine) (v : Env) : Stepper :=
  fun j s r t => ∃ a,p (j::v) a t ∧ Call N .plus s a r

/-- Big-step semantics of the binary stack controller. Each dispatch
    (including an iteration or a recursive node) uses one slot. -/
def Exec (N : ℕ) : Code → Engine
 | .val k => fun _ r t => Fits N (encode k) ∧ r = encode k ∧ t=1
 | .arg k => fun v r t => k ≤ N ∧ Room N v ∧ r = v[k]?.getD [] ∧ t=1
 | .tail c => fun v r t => ∃ i,Exec N c v.tail r i ∧ t=i+1
 | .bin o p q => fun v r t => ∃ x y i j, Exec N p v x i ∧ Exec N q v y j ∧
     Call N o x y r ∧ t=i+j+1
 | .power p q => fun v r t => ∃ x y i j k, Exec N p v x i ∧ Exec N q v y j ∧
     Sweep N (powerStep N x) y [true] y r k ∧ t=i+j+k+1
 | .last n p => fun v r t => ∃ k l i j, Exec N n v k i ∧ Call N .plus k [true] l ∧
     Sweep N (searchStep (Exec N p) v) l [] l r j ∧ t=i+j+1
 | .total n p => fun v r t => ∃ k l i j, Exec N n v k i ∧ Call N .plus k [true] l ∧
     Sweep N (sumStep N (Exec N p) v) l [] l r j ∧ t=i+j+1
 | .loop n a p => fun v r t => ∃ k s i j m, Exec N n v k i ∧ Exec N a v s j ∧
     Sweep N (fun l y => Exec N p (y::l::v)) k s k r m ∧ t=i+j+m+1
 | .fork n s a b c d f => fun v r t => ∃ k u i j m, Exec N n v k i ∧ Exec N s v u j ∧
     Branch N (Exec N a) (Exec N b) (Exec N c) (Exec N d) (Exec N f) k u r m ∧ t=i+j+m+1

def words (v : List ℕ) := v.map encode
@[simp] lemma words_nil : words [] = [] := rfl
@[simp] lemma words_cons (x : ℕ) (v : List ℕ) : words (x::v) = encode x :: words v := rfl
lemma Room.cons {v : Env} {N x : ℕ} (h : Room N v) (p : width x ≤ N) :
    Room N (encode x :: v) := by
  intro w m
  rcases List.mem_cons.mp m with rfl|a
  · exact (length_le _).trans p
  · exact h w a
lemma roomNil (N : ℕ) : Room N [] := by simp [Room]
lemma enc_inj : Function.Injective encode := fun a b e => by simpa using congrArg value e
lemma one {N : ℕ} (h : 1 ≤ N) : width 1 ≤ N := by simpa [width] using h
lemma sweep {N l : ℕ} (f : Stepper) (a cost : ℕ → ℕ)
    (h : ∀ j < l, width j ≤ N)
    (u : ∀ j < l, ∃ t, f (encode j) (encode (a j)) (encode (a (j+1))) t ∧ t+1 ≤ 2*cost j) :
    ∃ t, Sweep N f (encode l) (encode (a 0)) (encode l) (encode (a l)) t ∧
      t ≤ 2 * ∑ i ∈ range l, cost i := by
  suffices ∀ m ≤ l, ∃ t, Sweep N f (encode l) (encode (a 0)) (encode m) (encode (a m)) t ∧
      t ≤ 2 * ∑ i ∈ range m, cost i from this _ le_rfl
  intro m hm
  induction m with
  | zero => rw [enc0]; exact ⟨_,.start, Nat.zero_le _⟩
  | succ j ih =>
    obtain ⟨t,r,w⟩ := ih (by omega)
    obtain ⟨k,s,z⟩ := u j hm
    have d := h j hm
    have b : Call N .plus (encode j) [true] (encode (j+1)) := by
      rw [←enc1]; exact call _ d (one ((wpos _).trans d))
    exact ⟨_,.next r (fun e => (Nat.ne_of_lt hm) (enc_inj e)) b s,by rw [sum_range_succ]; omega⟩

def Sim (N : ℕ) (c : Code) (v : List ℕ) :=
  ∃ t, Exec N c (words v) (encode (c.run v)) t ∧ t+1 ≤ 2*c.time v
def Works (c : Code) := ∀ N v, Room N (words v) → c.time v ≤ N → Sim N c v
end PriceTime.Binary
