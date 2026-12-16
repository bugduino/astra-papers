import HazardFPT

/-!
A fixed program over immutable binary cells. The empty pointer is the
only atom. The first and second projections of an atom return the atom.
A fold saves one pointer per list cell and calls a single fixed body
on the environment, head and accumulated result. Branches are lazy.
The bounds below count pointer operations, including every fold step.
-/
namespace Hazard.Machine

inductive Cell where
  | nil
  | pair (a b : Cell)
  deriving DecidableEq

namespace Cell

def left : Cell → Cell
  | nil => nil
  | pair a _ => a

def right : Cell → Cell
  | nil => nil
  | pair _ b => b

def spine : Cell → List Cell
  | nil => []
  | pair a b => a :: spine b

def line (xs : List Cell) : Cell := xs.foldr pair nil

@[simp] theorem spine_line (xs : List Cell) : (line xs).spine = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact congrArg (List.cons a) ih

def num (n : ℕ) := line (List.replicate n nil)
def flag (b : Bool) := if b then pair nil nil else nil

@[simp] theorem num_succ (n : ℕ) : num (n+1) = pair nil (num n) := by
  simp only [num,List.replicate_succ,line,List.foldr_cons]

@[simp] theorem num_zero : num 0 = nil := rfl
@[simp] theorem span_num (n : ℕ) : (num n).spine.length = n := by simp [num]

end Cell
open Cell

inductive Code where
  | val | empty
  | fst (p : Code) | snd (p : Code)
  | cons (p q : Code)
  | seq (p q : Code)
  | test (b p q : Code)
  | fold (source init step : Code)

abbrev Action := Cell → Cell × ℕ

def sweep (step : Action) (e : Cell) (v : Cell × ℕ) : List Cell → Cell × ℕ
  | [] => (v.1,v.2+1)
  | x :: xs =>
    let z := sweep step e v xs
    let r := step (Cell.pair e (Cell.pair x z.1))
    (r.1,z.2+r.2+6)

def run : Code → Action
  | .val,e => (e,1)
  | .empty,_ => (nil,1)
  | .fst p,e => let v := run p e; (v.1.left,v.2+1)
  | .snd p,e => let v := run p e; (v.1.right,v.2+1)
  | .cons p q,e =>
    let v := run p e
    let w := run q e
    (Cell.pair v.1 w.1,v.2+w.2+1)
  | .seq p q,e =>
    let v := run p e
    let w := run q v.1
    (w.1,v.2+w.2+1)
  | .test b p q,e =>
    let v := run b e
    let w := if v.1 = nil then run q e else run p e
    (w.1,v.2+w.2+1)
  | .fold p q r,e =>
    let v := run p e
    let w := sweep (run r) e (run q e) v.1.spine
    (w.1,v.2+w.2+1)

/-- The domain may encode a promise. Only the initial tree is visible
to the program. The external size bound is used solely in the proof. -/
structure Task (I : Type) where
  env : I → Cell
  base : I → ℕ
  large : ∀ i, 2 ≤ base i

variable {I J : Type} {t : Task I} {s : Task J}

def Fits (t : Task I) (f : I → ℕ) := ∃ c : ℕ, ∀ i, f i ≤ (t.base i)^c

def Runs (t : Task I) (f : I → Cell) := ∃ p : Code,
  (∀ i, (run p (t.env i)).1 = f i) ∧ Fits t (fun i => (run p (t.env i)).2)

namespace Fits
variable {f g : I → ℕ}
theorem mono (h : Fits t f) (k : ∀ i, g i ≤ f i) : Fits t g := by
  obtain ⟨c,h⟩ := h
  exact ⟨c,fun i => (k i).trans (h i)⟩

theorem times (h : Fits t f) (k : Fits t g) : Fits t (fun i => f i * g i) := by
  obtain ⟨c,h⟩ := h
  obtain ⟨d,k⟩ := k
  exact ⟨c+d,fun i => by rw [pow_add]; exact Nat.mul_le_mul (h i) (k i)⟩

theorem plus (h : Fits t f) (k : Fits t g) : Fits t (fun i => f i + g i) := by
  obtain ⟨c,h⟩ := h
  obtain ⟨d,k⟩ := k
  refine ⟨c+d+1,fun i => ?_⟩
  have two := t.large i
  have pos : 0 < t.base i := by omega
  rw [pow_succ]
  exact (Nat.add_le_add ((h i).trans (Nat.pow_le_pow_right pos (Nat.le_add_right c d)))
    ((k i).trans (Nat.pow_le_pow_right pos (Nat.le_add_left d c)))).trans
    (by rw [← mul_two]; exact Nat.mul_le_mul_left _ two)

theorem const (n : ℕ) : Fits t (fun _ => n) :=
  ⟨n,fun i => (Nat.lt_two_pow_self (n:=n)).le.trans (Nat.pow_le_pow_left (t.large i) n)⟩

theorem base : Fits t t.base := ⟨1,by simp⟩

theorem sub (h : Fits t f) (a : J → I) (b : ∀ j, t.base (a j) = s.base j) :
    Fits s (fun j => f (a j)) := by
  obtain ⟨c,h⟩ := h
  exact ⟨c,fun j => by rw [← b j]; exact h _⟩
end Fits

structure Access (s : Task J) (t : Task I) where
  atIndex : J → I
  size : ∀ j, t.base (atIndex j) = s.base j
  read : Runs s (fun j => t.env (atIndex j))

instance : CoeFun (Access s t) (fun _ => J → I) := ⟨Access.atIndex⟩

namespace Runs
variable {f g : I → Cell}

theorem input : Runs t t.env := ⟨.val,fun _ => rfl,Fits.const 1⟩
theorem empty : Runs t (fun _ => nil) := ⟨.empty,fun _ => rfl,Fits.const 1⟩

theorem cast (h : Runs t f) (e : ∀ i, f i = g i) : Runs t g := funext e ▸ h

theorem fst (h : Runs t f) : Runs t (fun i => (f i).left) := by
  obtain ⟨p,h,b⟩ := h
  exact ⟨.fst p,fun i => congrArg Cell.left (h i), b.plus (.const 1)⟩

theorem snd (h : Runs t f) : Runs t (fun i => (f i).right) := by
  obtain ⟨p,h,b⟩ := h
  exact ⟨.snd p,fun i => congrArg Cell.right (h i), b.plus (.const 1)⟩

theorem both (h : Runs t f) (k : Runs t g) : Runs t (fun i => Cell.pair (f i) (g i)) := by
  obtain ⟨p,h,b⟩ := h
  obtain ⟨q,k,c⟩ := k
  exact ⟨.cons p q,fun i => congrArg₂ Cell.pair (h i) (k i), (b.plus c).plus (.const 1)⟩

theorem pull (h : Runs t f) (x : Access s t) : Runs s (fun j => f (x j)) := by
  obtain ⟨p,h,b⟩ := h
  obtain ⟨q,k,c⟩ := x.read
  refine ⟨.seq q p,fun j => ?_,((c.plus (b.sub x x.size)).plus (.const 1)).mono fun j => ?_⟩
  · simp only [run,k,h]
  · simp only [run,k,le_refl]

theorem literal (x : Cell) : Runs t (fun _ => x) := by
  induction x with
  | nil => exact empty
  | pair a b ha hb => exact ha.both hb

theorem cond {b : I → Bool} (hb : Runs t (fun i => Cell.flag (b i))) (h : Runs t f) (k : Runs t g) :
    Runs t (fun i => if b i then f i else g i) := by
  obtain ⟨a,u,d⟩ := hb
  obtain ⟨p,h,v⟩ := h
  obtain ⟨q,k,w⟩ := k
  refine ⟨.test a p q,fun i => ?_,((d.plus (v.plus w)).plus (.const 1)).mono fun i => ?_⟩
  · cases e : b i <;> simp [run,u,e,Cell.flag,h,k]
  · simp only [run]; split <;> omega
end Runs

theorem Fits.pull {f : I → ℕ} (h : Fits t f) (x : Access s t) : Fits s (fun j => f (x j)) :=
  h.sub x x.size

def Access.comp {K : Type} {r : Task K} (x : Access s t) (y : Access r s) : Access r t :=
  ⟨fun k => x (y k),fun k => (x.size (y k)).trans (y.size k),x.read.pull y⟩

#print axioms Runs.pull

end Hazard.Machine
