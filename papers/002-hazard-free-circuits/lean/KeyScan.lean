import KeyRows

/-!
Comparison uses unary counters, so it remains valid even when a
unit-cost comparison of arbitrary natural numbers is unavailable.
The length charge uses only the query. A failed search is included.
-/
namespace Hazard.Build.Direct.Flat

def tally : ℕ → ℕ → Bool × ℕ
  | 0,0 => (true,1)
  | 0,_+1 | _+1,0 => (false,1)
  | i+1,j+1 =>
    let t := tally i j
    (t.1,t.2+1)

theorem tally_spec (a b : ℕ) :
    ((tally a b).1 = true ↔ a=b) ∧ (tally a b).2 ≤ a+1 := by
  induction a generalizing b with
  | zero => cases b <;> simp [tally]
  | succ a ih =>
    cases b with
    | zero => simp [tally]
    | succ b =>
      simp only [tally,Nat.succ.injEq]
      exact ⟨(ih b).1,Nat.succ_le_succ (ih b).2⟩

def same : Digits → Digits → Bool × ℕ
  | [],[] => (true,1)
  | [],_::_ | _::_,[] => (false,1)
  | a::x,b::y =>
    let h := tally a b
    let t := same x y
    (h.1 && t.1,h.2+t.2+3)

theorem same_spec (x y : Digits) (n : ℕ) (h : ∀ a ∈ x, a ≤ n) :
    ((same x y).1 = true ↔ x=y) ∧ (same x y).2 ≤ x.length*(n+4)+1 := by
  induction x generalizing y with
  | nil => cases y <;> simp [same]
  | cons a xs ih =>
    cases y with
    | nil => simp [same]
    | cons b ys =>
      obtain ⟨he,ht⟩ := ih ys (fun _ hx => h _ (List.mem_cons_of_mem _ hx))
      have := h a (List.mem_cons_self ..)
      have := (tally_spec a b).2
      simp only [same,Bool.and_eq_true,(tally_spec a b).1,he,List.cons.injEq,
        List.length_cons,Nat.succ_mul]
      exact ⟨trivial,by omega⟩

def scan (x : Digits) : Slots Digits → Option ℕ × ℕ
  | [] => (none,1)
  | (key,i)::tail =>
    let t := same x key
    if t.1 then (some i,t.2+2)
    else
      let z := scan x tail
      (z.1,t.2+z.2+2)

def scanTime (l w n : ℕ) := l*(w*(n+4)+3)+1

theorem scan_bound (x : Digits) (slots : Slots Digits) (n : ℕ) (h : ∀ a ∈ x, a ≤ n) :
    (scan x slots).2 ≤ scanTime slots.length x.length n := by
  induction slots with
  | nil => simp [scan,scanTime]
  | cons a l ih =>
    obtain ⟨key,i⟩ := a
    have := (same_spec x key n h).2
    unfold scanTime at *
    rw [scan,List.length_cons,Nat.succ_mul]
    dsimp only
    split <;> dsimp only <;> omega

variable {T C I : Type} {m k : ℕ} [DecidableEq C]

def access (l : Slots Digits) (x : Digits) : Gen I :=
  match (scan x l).1 with
  | none => constant false
  | some i => use i

def coded (cs : List C) (l : Slots (State m C k)) : Slots Digits :=
  l.map fun entry => (encode cs entry.1,entry.2)

theorem access_eq (cs : List C) (blank : C) (full : ∀ c, c ∈ cs)
    (l : Slots (State m C k)) (x : State m C k) :
    (access (coded cs l) (encode cs x) : Gen I) = saved l x := by
  unfold access coded
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨y,i⟩ := a
    have eq := (same_spec _ (encode cs y) _ (digits cs full x)).1
    rw [List.map_cons,scan,saved]
    dsimp only
    have h := eq.trans (injective cs blank full).eq_iff
    by_cases he : x = y
    · rw [if_pos (h.mpr he),if_pos he]
    · rw [if_neg (mt h.mp he),if_neg he]; exact ih

theorem scan_key (cs : List C) (full : ∀ c, c ∈ cs)
    (l : Slots Digits) (x : State m C k) :
    (scan (encode cs x) l).2 ≤ scanTime l.length (m+2) (k+cs.length) := by
  simpa only [length] using scan_bound _ l _ (digits cs full x)

#print axioms access_eq
#print axioms scan_key

end Hazard.Build.Direct.Flat
