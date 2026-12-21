import BitAccess
namespace PriceTime.Binary.Meter
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {N i j k l t : ℕ} {x y z u v r a b : Word} {e : Env}

/-- At each visit to the loop head, probe the counter against the
    bound. Charge the terminal visit as well. -/
inductive Laps (f : Stepper) (bound init : Word) : Word → Word → ℕ → Prop
 | start : Laps f bound init [] init (probe [] bound).2
 | next {j u v j' : Word} {m t : ℕ} :
   Laps f bound init j u m → (probe j bound).1 = false →
   (inc j).out = j' → f j u v t →
   Laps f bound init j' v (m+t+((inc j).ticks+(probe j' bound).2+1))

def Exhaust (f : Stepper) (limit init z : Word) (t : ℕ) :=
  ∃ j, Laps f limit init j z t ∧ (probe j limit).1 = true

inductive Tree (a b c d join : Engine) : Word → Word → Word → ℕ → Prop
 | leaf {s} : Tree a b c d join [] s s 1
 | node {n l s u v w z x y r t out : Word} {ta tb tc td tj i j k m : ℕ} :
   n.isEmpty = false → (dec n).out = l →
   a [l,s] u ta → Tree a b c d join l u x i →
   b [x,l,s] v tb → Tree a b c d join l v y j →
   c [l,s] w tc → Tree a b c d join l w r k →
   d [r,l,s] z td → Tree a b c d join l z t m →
   join [t,r,y,x,l,s] out tj →
   Tree a b c d join n s out (ta+tb+tc+td+tj+(i+j+k+m)+(dec n).ticks+1)

def mulBy (x : Word) : Stepper :=
  fun _ s v t => (operate .times s x).out = v ∧ t=(operate .times s x).ticks
def addIn (p : Engine) (v : Env) : Stepper :=
  fun j s r t => ∃ a k,p (j::v) a k ∧ (operate .plus s a).out = r ∧ t=k+(operate .plus s a).ticks

/-- Big-step semantics over stacks. Alphabet, controller and finite
    program are fixed. The time component is a result, never an input. -/
def Run : Code → Engine
 | .val k => fun _ r t => r = (copy (encode k)).out ∧ t=(copy (encode k)).ticks
 | .arg k => fun v r t => r = (fetch k v).out ∧ t=(fetch k v).ticks
 | .tail c => fun v r t => ∃ i,Run c v.tail r i ∧ t=i+1
 | .bin o p q => fun v r t => ∃ x y i j, Run p v x i ∧ Run q v y j ∧
     (operate o x y).out = r ∧ t=i+j+(operate o x y).ticks+1
 | .power p q => fun v r t => ∃ x y i j k, Run p v x i ∧ Run q v y j ∧
     Exhaust (mulBy x) y [true] r k ∧ t=i+j+k+1
 | .last n p => fun v r t => ∃ k l i j, Run n v k i ∧ (inc k).out = l ∧
     Exhaust (searchStep (Run p) v) l [] r j ∧ t=i+j+(inc k).ticks+1
 | .total n p => fun v r t => ∃ k l i j, Run n v k i ∧ (inc k).out = l ∧
     Exhaust (addIn (Run p) v) l [] r j ∧ t=i+j+(inc k).ticks+1
 | .loop n a p => fun v r t => ∃ k s i j m, Run n v k i ∧ Run a v s j ∧
     Exhaust (fun l y => Run p (y::l::v)) k s r m ∧ t=i+j+m+1
 | .fork n s a b c d f => fun v r t => ∃ k u i j m, Run n v k i ∧ Run s v u j ∧
     Tree (Run a) (Run b) (Run c) (Run d) (Run f) k u r m ∧ t=i+j+m+1

def Advances (N : ℕ) (f g : Stepper) := ∀ ⦃j x y t⦄, f j x y t →
    ∃ k, g j x y k ∧ k ≤ slotCost N*t+16*unit N
lemma laps {f g : Stepper} (p : Advances N f g) (h : Sweep N f x y z u t) :
    ∃ k, Laps g x y z u k ∧ k ≤ slotCost N*t+1 := by
  induction h with
  | start =>
    refine ⟨_,.start,?_⟩
    have := (probe_ok [] x).2; simp_all
  | @next j u v j' m t _ e c r ih =>
    obtain ⟨i,q,a⟩ := ih
    obtain ⟨k,s,b⟩ := p r
    have d := guard c x
    refine ⟨_,.next q (by rw [(probe_ok ..).1]; simp [e]) c.out s,?_⟩
    rw [mul_add,mul_one,mul_add]; simp only [slot] at *; omega
lemma done {f g : Stepper} (p : Advances N f g) (h : Sweep N f x y x u t) :
    ∃ k, Exhaust g x y u k ∧ k ≤ slotCost N*t+1 := by
  obtain ⟨k,r,h⟩ := laps p h
  exact ⟨_,⟨_,r,by simp [(probe_ok ..).1]⟩,h⟩
def Covers (N : ℕ) (p q : Engine) := ∀ ⦃e x t⦄, p e x t → ∃ k, q e x k ∧ k ≤ slotCost N*t
lemma tree {a b c d f A B C D F : Engine}
    (ha : Covers N a A) (hb : Covers N b B) (hc : Covers N c C) (hd : Covers N d D)
    (hf : Covers N f F) (h : Branch N a b c d f x y z t) :
    ∃ k, Tree A B C D F x y z k ∧ k ≤ slotCost N*t := by
  have pos := (bounds N).2.2.1
  induction h with
  | leaf => exact ⟨_,.leaf,by rw [slot,mul_one]; omega⟩
  | @node n l s u v w z x y r t out ta tb tc td tj i j k m e q a1 _ b1 _ c1 _ d1 _ f1 i1 i2 i3 i4 =>
    obtain ⟨_,e1,w1⟩ := ha a1
    obtain ⟨_,e2,w2⟩ := hb b1
    obtain ⟨_,e3,w3⟩ := hc c1
    obtain ⟨_,e4,w4⟩ := hd d1
    obtain ⟨_,e5,w5⟩ := hf f1
    obtain ⟨_,r1,u1⟩ := i1
    obtain ⟨_,r2,u2⟩ := i2
    obtain ⟨_,r3,u3⟩ := i3
    obtain ⟨_,r4,u4⟩ := i4
    have g : (dec n).ticks ≤ unit N := q.cost.trans (bounds N).1
    refine ⟨_,.node (by simpa using e) q.out e1 r1 e2 r2 e3 r3 e4 r4 e5,?_⟩
    simp only [mul_add,mul_one,slot] at *
    omega
end PriceTime.Binary.Meter
