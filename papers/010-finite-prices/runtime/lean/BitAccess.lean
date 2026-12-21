import BitCoherence
namespace PriceTime.Binary.Meter
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {N i j k l t : ℕ} {x y z u v r a b : Word} {e : Env}

/- A bit stack is a persistent list. Read the top or end marker, pop,
   push, save or restore the top link. A frame has a fixed number of
   links. Ticks count a fixed finite set of such actions per local step.
   This layer takes no clock, width or advice as input. -/
def probe : Word → Word → Bool × ℕ
 | [],[] => (true,1)
 | [],_::_ | _::_,[] => (false,1)
 | c::s,d::w =>
    if c=d then let h := probe s w; (h.1,h.2+1) else (false,1)
lemma probe_ok (s w : Word) :
    (probe s w).1 = decide (s=w) ∧ (probe s w).2 ≤ s.length+1 := by
  induction s generalizing w with
  | nil => cases w <;> simp [probe]
  | cons c s ih =>
    cases w with
    | nil => simp [probe]
    | cons d w =>
      by_cases f : c=d
      · subst d; simp [probe,(ih w).1]; have := (ih w).2; omega
      · simp [probe,f]
def copy : Word → Result
 | [] => ⟨[],1⟩
 | b::w => let p := copy w; ⟨b::p.out,p.ticks+1⟩
@[simp] lemma copy_ok (w : Word) : (copy w).out = w ∧ (copy w).ticks = w.length+1 := by
  induction w <;> simp_all [copy]

/-- k is fixed in the program. Skip k delimited arguments and read the
    next one. Charge a bit scan even for each skipped word. -/
def fetch : ℕ → Env → Result
 | _,[] => ⟨[],1⟩
 | 0,w::_ => copy w
 | k+1,w::v =>
    let p := fetch k v
    ⟨p.out,(copy w).ticks+p.ticks⟩
lemma fetch_ok (k : ℕ) (h : Room N e) :
    (fetch k e).out = e[k]?.getD [] ∧ (fetch k e).ticks ≤ (k+1)*(N+1) := by
  induction k generalizing e with
  | zero =>
    cases e with
    | nil => simp [fetch]
    | cons w v => simp [fetch,(copy_ok w).1,(copy_ok w).2,h w (by simp)]
  | succ k ih =>
    cases e with
    | nil => simp [fetch,Nat.succ_mul]; omega
    | cons w v =>
      obtain ⟨a,b⟩ := ih (e:=v) (fun u m => h u (List.mem_cons_of_mem _ m))
      have := h w (by simp)
      simp only [fetch,a,(copy_ok w).2,List.getElem?_cons_succ]
      constructor
      · simp
      · rw [Nat.succ_mul (k+1)]; omega

/-- Ripple visits one Boolean cell per nonterminal descent. -/
def passes : Word → Word → ℕ
 | [],[] => 1
 | [],_::v => passes [] v + 1
 | _::u,v => passes u v.tail + 1
termination_by u v => u.length+v.length
decreasing_by all_goals simp [List.length_tail] <;> omega
lemma ripple_bound (s : Bool) (x y : Word) (c : Bool) :
    passes x y ≤ scan x y ∧ (ripple s x y c).1.length ≤ passes x y := by
  by_cases h : x=[] ∧ y=[]
  · rcases h with ⟨rfl,rfl⟩
    rw [ripple,dif_pos ⟨rfl,rfl⟩,passes]
    exact ⟨by simp [scan],push_len _ _⟩
  have E : passes x y = passes x.tail y.tail + 1 := by
    cases x <;> cases y <;> first | contradiction | simp [passes] at *
  have p := ripple_bound s x.tail y.tail (cell s (low x) (low y) c).2
  rw [E,ripple,dif_neg h]
  exact ⟨(Nat.succ_le_succ p.1).trans (scan_step _ _ h),(push_len ..).trans (Nat.succ_le_succ p.2)⟩
termination_by x.length+y.length
decreasing_by have := scan_step _ _ h; unfold scan at this; omega

def unit (N : ℕ) := allowance N + (N+2)^2 + 1
lemma slot (N : ℕ) : slotCost N = 128*unit N := rfl
lemma bounds (N : ℕ) :
    allowance N ≤ unit N ∧ (N+1)*(N+1) ≤ unit N ∧ N+1 ≤ unit N ∧
    (N+1)*(N+4) ≤ 2*unit N := by
  unfold unit; constructor
  · omega
  refine ⟨?_,?_,?_⟩ <;> nlinarith
def inc (x : Word) := operate .plus x [true]
def dec (x : Word) := operate .minus x [true]
lemma guard (h : Call N .plus x [true] y) (z : Word) :
    (inc x).ticks + (probe y z).2 + 1 ≤ 4*unit N := by
  have c : (inc x).ticks ≤ unit N := h.cost.trans (bounds N).1
  have p := ripple_bound false x [true] false
  have r : y.length ≤ (inc x).ticks := by rw [← h.out]; exact p.2.trans p.1
  have := (probe_ok y z).2
  have := (bounds N).2.2.1
  omega
end PriceTime.Binary.Meter
