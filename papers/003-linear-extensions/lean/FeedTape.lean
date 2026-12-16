import RegisterVerifier

/-! Working in whole blocks, reflect the block positions but keep the
bits inside each block in order. The original input begins at block 0. -/
namespace Study003.Feed
open Blocks Sweep Tape
variable {Q : Type} {k : ℕ}

def zero : Letter k := fun _ => false
def mark : Letter k := fun _ => true

def plain (k : ℕ) : Alphabet (Letter k) k := ⟨zero,id,id,fun _ => rfl,rfl⟩

abbrev spot (q : Q) (l r : List (Letter k)) := atHead (plain k) q l r

variable (m : Device Q k) {q q' : Q} {a b : Letter k}

theorem right (l r : List (Letter k)) (h : m.act q a = (q',b,.right)) :
    step m (spot q l (a::r)) = spot q' (b::l) r :=
  Sweep.right (plain k) m.start m.accept m.act l r h

theorem left (u : Letter k) (l r : List (Letter k)) (h : m.act q a = (q',b,.left)) :
    step m (spot q (u::l) (a::r)) = spot q' l (u::b::r) :=
  Sweep.left (plain k) m.start m.accept m.act u l r h

theorem stay (l r : List (Letter k)) (h : m.act q a = (q',b,.stay)) :
    step m (spot q l (a::r)) = spot q' l (b::r) :=
  Sweep.stay (plain k) m.start m.accept m.act l r h

def flip : Dir → Dir | .left => .right | .right => .left | .stay => .stay
def reflect : Device Q k where
  start := m.start
  accept := m.accept
  act q b := let r := m.act q b; (r.1,r.2.1,flip r.2.2)

def mirror (c : Scene Q k) : Scene Q k := ⟨c.state,fun i => c.tape (-i)⟩

theorem mirror_step (c : Scene Q k) :
    mirror (step (reflect m) c) = step m (mirror c) := by
  have eq (d : Dir) : (flip d).z = -d.z := by cases d <;> rfl
  simp only [mirror,reflect,step,neg_zero,eq]
  congr 1
  funext i
  simp only [← neg_add,neg_eq_zero]

theorem mirror_many (c : Scene Q k) (t : ℕ) :
    mirror ((step (reflect m))^[t] c) = (step m)^[t] (mirror c) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',mirror_step,ih]

theorem leftBlank (q : Q) (rs : List (Letter k)) :
    spot q [] rs = spot q [zero] rs := by
  unfold spot atHead
  congr 1
  funext i
  cases i with
  | ofNat n => rfl
  | negSucc n => cases n <;> rfl

end Study003.Feed
