import BitTiming
namespace PriceTime.Binary.Meter
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {N i j k l t : ℕ} {x y z u v r a b : Word} {e : Env}

/-- Unary inputs are separate tapes. countBits ignores the marks'
    values and counts the cells up to the end of each tape. -/
lemma count (p : Count N x y t) :
    (countBits x).out = y ∧ (countBits x).ticks ≤ slotCost N*t := by
  have b := (bounds N).2.2.1
  induction p with
  | stop => exact ⟨rfl,by simp [countBits,slot]; omega⟩
  | @more t x y k _ h ih =>
    have : scan x [true] ≤ unit N := h.cost.trans (bounds N).1
    simp only [countBits,ih.1]
    constructor
    · exact h.out
    · rw [mul_add,mul_one]; simp only [slot] at *; omega

inductive Read : Word → Word → Word → ℕ → Prop
 | stop : Read [] [] [] 1
 | more {k j b t x m} : k.isEmpty = false → (dec k).out = j → Read j t x m →
    Read k (b::t) (push b x) (m+(dec k).ticks+1)

lemma consume (p : Take N x y z t) :
    ∃ k, Read x y z k ∧ k ≤ slotCost N*t := by
  have b := (bounds N).2.2.1
  induction p with
  | stop => exact ⟨_,.stop,by rw [mul_one,slot]; omega⟩
  | @more k j b t x m f h _ ih =>
    obtain ⟨_,r,w⟩ := ih
    have : (dec k).ticks ≤ unit N := h.cost.trans (bounds N).1
    exact ⟨_,.more (by simpa using f) h.out r,by rw [mul_add,mul_one]; simp only [slot] at *; omega⟩

/-- Write to an append-only tape. The old prefix is never read. -/
def emit (w : Writer) (e : Env) : Stepper :=
  fun i a r t => ∃ x y k j, Run w.pos (i::e) x k ∧ Run w.neg (i::e) y j ∧
    r = a ++ send x y ∧ t = k+j+sendCost x y
def Output (w : Writer) (e : Env) (x : Word) (t : ℕ) :=
  ∃ k i j, Run w.len e k i ∧ Exhaust (emit w e) k [] x j ∧ t=i+j+1
lemma prints {w : Writer} (h : Print N w e x y z t) :
    ∃ k, Laps (emit w e) x [] y z k ∧ k ≤ slotCost N*t+1 := by
  induction h with
  | start =>
    refine ⟨_,.start,?_⟩
    have := (probe_ok [] x).2; simp_all
  | @next j l o u v i t k _ f c p q d ih =>
    obtain ⟨_,r,b⟩ := ih
    obtain ⟨_,s,m⟩ := expand N w.pos p
    obtain ⟨_,g,n⟩ := expand N w.neg q
    have := guard c x
    have := (bounds N).2.2.1
    refine ⟨_,.next r (by rw [(probe_ok ..).1]; simp [f]) c.out ⟨_,_,_,_,s,g,rfl,rfl⟩,?_⟩
    simp only [mul_add,mul_one,slot] at *
    omega
lemma writes {w : Writer} (h : Write N w e x t) :
    ∃ k, Output w e x k ∧ k ≤ slotCost N*t := by
  obtain ⟨_,_,_,p,q,rfl⟩ := h
  obtain ⟨_,a,b⟩ := expand N w.len p
  obtain ⟨_,c,d⟩ := prints q
  have := (bounds N).2.2.1
  refine ⟨_,⟨_,_,_,a,⟨_,c,by simp [(probe_ok ..).1]⟩,rfl⟩,?_⟩
  simp only [mul_add,mul_one,slot] at *
  omega

/-- End-to-end bit costs. There are no width, fuel or slot parameters
    in the operational rules. The controller reads the two lengths
    before requesting coins. -/
def Sample (s : Sampler) (x y coins out : Word) (t : ℕ) :=
  let n := countBits x
  let b := countBits y
  ∃ k seed i j l, Run s.request [n.out,b.out] k i ∧ Read k coins seed j ∧
    Output s.prices [seed,n.out,b.out] out l ∧ t=n.ticks+b.ticks+i+j+l+1

def Decide (c : Code) (x out : Word) (t : ℕ) :=
  let n := countBits x
  ∃ seed i j, Read n.out x seed i ∧ Run c [n.out,seed] out j ∧ t=n.ticks+i+j+1

theorem sampler {s : Sampler} (h : SampleRun s x y z u t) :
    ∃ k ≤ t, Sample s x y z u k := by
  obtain ⟨N,_,_,_,_,_,_,_,_,_,p,q,r,v,w,f⟩ := h
  obtain ⟨a,b⟩ := count p
  obtain ⟨c,d⟩ := count q
  obtain ⟨_,e,g⟩ := expand N _ r
  obtain ⟨_,l,m⟩ := consume v
  obtain ⟨_,j,k⟩ := writes w
  have := (bounds N).2.2.1
  simp only [Sample,a,c]
  refine ⟨_,?_,_,_,_,_,_,e,l,j,rfl⟩
  simp only [mul_add,mul_one,slot] at *
  omega
theorem test {c : Code} (h : DecideRun c x y t) : ∃ k ≤ t, Decide c x y k := by
  obtain ⟨N,_,_,_,f,p,q,h⟩ := h
  obtain ⟨_,l,m⟩ := consume p
  obtain ⟨_,e,g⟩ := expand N _ q
  have := f.trans (bounds N).2.2.2
  have := (bounds N).2.2.1
  refine ⟨_,?_,_,_,_,l,e,rfl⟩
  simp only [mul_add,mul_one,slot] at *
  omega
#print axioms sampler
#print axioms test
end PriceTime.Binary.Meter
