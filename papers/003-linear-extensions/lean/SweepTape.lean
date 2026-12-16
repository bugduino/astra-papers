import TapeSimulation

/-! A finite work alphabet on the block tape. The distinguished blank
is coded as a block of false bits. A list on each side of the head
specifies the nonblank part of the tape, closest cell first. -/
namespace Study003.Sweep
open Blocks

variable {A Q : Type} {k : ℕ}

structure Alphabet (A : Type) (k : ℕ) where
  blank : A
  put : A → Letter k
  get : Letter k → A
  read : ∀ a, get (put a) = a
  zero : put blank = fun _ => false

/-- A fixed finite table, chosen independently of the input length. -/
noncomputable def letters [Fintype A] (z : A) : Alphabet A (Fintype.card A) := by
  classical
  let e := Fintype.equivFin A
  let f : A → Letter (Fintype.card A) := fun x i => decide (x ≠ z ∧ e x = i)
  have inj : Function.Injective f := by
    intro x y he
    by_cases h : x = z
    · by_contra bad
      have hy : y ≠ z := by exact fun t => bad (h.trans t.symm)
      have := congrFun he (e y)
      simp [f,h,hy] at this
    · have hxy := congrFun he (e x)
      simp [f,h] at hxy
      exact hxy.2.symm
  letI : Nonempty A := ⟨z⟩
  exact ⟨z,f,Function.invFun f,Function.leftInverse_invFun inj,by funext i; simp [f]⟩

abbrev Rule (Q A : Type) := Q → A → Q × A × Dir

def device (e : Alphabet A k) (start accept : Q) (f : Rule Q A) : Device Q k where
  start := start
  accept := accept
  act q b := let t := f q (e.get b); (t.1,e.put t.2.1,t.2.2)

def view (e : Alphabet A k) (l r : List A) : ℤ → Letter k
  | .ofNat n => e.put (r[n]?.getD e.blank)
  | .negSucc n => e.put (l[n]?.getD e.blank)

def atHead (e : Alphabet A k) (q : Q) (l r : List A) : Scene Q k := ⟨q,view e l r⟩

variable (e : Alphabet A k) (s t : Q) (f : Rule Q A)
    {q q' : Q} {a b : A}

theorem right (l r : List A) (h : f q a = (q',b,.right)) :
    step (device e s t f) (atHead e q l (a::r)) = atHead e q' (b::l) r := by
  simp only [step,atHead,device,show view e l (a::r) 0 = e.put a from rfl, e.read,h,Dir.z]
  congr 1
  funext i
  cases i with
  | ofNat n =>
    rw [if_neg (by change (n:ℤ)+1 ≠ 0; omega)]
    change view e l (a::r) (.ofNat (n+1)) = _
    rfl
  | negSucc n =>
    cases n with
    | zero => rw [if_pos (by decide)]; rfl
    | succ n =>
      rw [if_neg (by omega),show Int.negSucc (n+1) + 1 = Int.negSucc n by omega]
      rfl

theorem left (u : A) (l r : List A) (h : f q a = (q',b,.left)) :
    step (device e s t f) (atHead e q (u::l) (a::r)) = atHead e q' l (u::b::r) := by
  simp only [step,atHead,device,show view e (u::l) (a::r) 0 = e.put a from rfl,e.read,h,Dir.z]
  congr 1
  funext i
  cases i with
  | ofNat n =>
    cases n with
    | zero => rw [if_neg (by decide)]; rfl
    | succ n =>
      cases n with
      | zero => rw [if_pos (by decide)]; rfl
      | succ n =>
        rw [if_neg (by change ((n+1+1:ℕ):ℤ)+ -1 ≠ 0; omega),
          show Int.ofNat (n+1+1) + -1 = Int.ofNat (n+1) by
            change ((n+1+1:ℕ):ℤ) + -1 = ((n+1:ℕ):ℤ)
            omega]
        rfl
  | negSucc n =>
    rw [if_neg (by omega),show Int.negSucc n + -1 = Int.negSucc (n+1) by omega]
    rfl

theorem stay (l r : List A) (h : f q a = (q',b,.stay)) :
    step (device e s t f) (atHead e q l (a::r)) = atHead e q' l (b::r) := by
  simp only [step,atHead,device,show view e l (a::r) 0 = e.put a from rfl, e.read,h,Dir.z,add_zero]
  congr 1
  funext i
  cases i with
  | ofNat n =>
    cases n with
    | zero => rw [if_pos (show Int.ofNat 0 = 0 from rfl)]; rfl
    | succ n => rw [if_neg (by change ((n+1:ℕ):ℤ) ≠ 0; omega)]; rfl
  | negSucc n => rw [if_neg (by simp)]; rfl

theorem pad (q : Q) (l : List A) :
    atHead e q l [] = atHead e q l [e.blank] := by
  unfold atHead
  congr 1
  funext i
  cases i with
  | ofNat n => cases n <;> simp [view]
  | negSucc n => rfl

theorem at_zero (q : Q) (l r : List A) :
    e.get ((atHead e q l r).tape 0) = r[0]?.getD e.blank := e.read _

end Study003.Sweep
