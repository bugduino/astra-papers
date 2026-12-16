import Bounded

/-!
Run the three fixed formulas of a program. Keep one old vector during
a round, produce the entire new vector and discard the old one.
All rounds have the same size, read from the unary input prefix.
-/
namespace Study003.Bounded
open Uniform Representation Tape

structure Code where
  start : Form
  next : Form
  answer : Form

structure Block where
  bits : List Bool
  cost : ℕ

def Code.fill (f : Form) (d : Data) : Block :=
  let v := List.ofFn fun i : Fin d.dim => f.run d [i.val]
  ⟨v.map Run.value,(v.map Run.cost).sum + 5*d.dim+1⟩

namespace Code
variable (c : Code) (d : Data) (f : Form) (n : ℕ) {m : ℕ}

theorem size_fill : (fill f d).bits.length = d.dim := by
  simp [fill]

theorem get_fill (i : Fin d.dim) :
    (fill f d).bits[i.val]?.getD false = (f.run d [i.val]).value := by
  simp [fill,List.getElem?_ofFn,i.isLt]

def unitCost (f : Form) (m : ℕ) := m*f.budget m+5*m+1

theorem fill_bound (h : Bound d m) : (fill f d).cost ≤ unitCost f m := by
  simp only [fill,unitCost]
  refine Nat.succ_le_succ (Nat.add_le_add ?_ (Nat.mul_le_mul_left 5 h.1))
  refine (List.sum_le_card_nsmul _ (f.budget m) ?_).trans ?_
  · intro x hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    exact Form.cost h _ _
  · rw [List.length_map,List.length_ofFn,smul_eq_mul]
    exact Nat.mul_le_mul_right _ h.1

def rounds : ℕ → Block
  | 0 => fill c.start d
  | t+1 =>
    let z := rounds t
    let a := fill c.next {d with aux := z.bits}
    ⟨a.bits,z.cost+a.cost+1⟩

theorem size_rounds (r : ℕ) : (c.rounds d r).bits.length = d.dim := by
  cases r
  · exact size_fill _ _
  · exact size_fill _ _

theorem next_bound (h : Bound d m) (r : ℕ) :
    Bound {d with aux := (c.rounds d r).bits} m :=
  ⟨h.1,h.2.1,h.2.2.1,(size_rounds c d r).le.trans h.1,h.2.2.2.2⟩

theorem rounds_bound (h : Bound d m) (r : ℕ) :
    (c.rounds d r).cost ≤ unitCost c.start m + r*(unitCost c.next m + 1) := by
  induction r with
  | zero => simpa [rounds] using fill_bound d c.start h
  | succ r ih =>
    rw [rounds,Nat.succ_mul,← add_assoc,← add_assoc]
    exact Nat.succ_le_succ (Nat.add_le_add ih (fill_bound _ _ (next_bound c d h r)))

def prepare (xs w : List Bool) : Data := ⟨xs,w,[],orderSize xs⟩
def finalData (xs w : List Bool) : Data :=
  let init := prepare xs w
  {init with aux := (c.rounds init init.dim).bits}

def execute (xs w : List Bool) : Run :=
  let init := prepare xs w
  let z := c.rounds init init.dim
  let a := c.answer.run {init with aux := z.bits} []
  ⟨a.value,5*(xs.length+w.length+1)+z.cost+a.cost⟩

theorem result (xs w : List Bool) : (c.execute xs w).value = true ↔
    Holds (c.finalData xs w) [] c.answer := Iff.rfl

def bound (l : ℕ) := width l + (l+1)
def budget (l : ℕ) :=
  let b := bound l
  5*(l+width l+1) + (unitCost c.start b + l*(unitCost c.next b + 1)) + c.answer.budget b

theorem bound_poly : Poly bound := width_poly.add (Poly.id.add (.const 1))

theorem unit_poly : Poly (fun l => unitCost f (bound l)) :=
  ((bound_poly.mul (Form.poly bound_poly f)).add ((Poly.const 5).mul bound_poly)).add (.const 1)

theorem polynomial : Poly c.budget :=
  (((Poly.const 5).mul ((Poly.id.add width_poly).add (.const 1))).add
    ((unit_poly c.start).add (Poly.id.mul ((unit_poly c.next).add (.const 1))))).add
      (Form.poly bound_poly c.answer)

theorem clock (xs w : List Bool) (hw : w.length = width xs.length) :
    (c.execute xs w).cost ≤ c.budget xs.length := by
  have le := orderSize_le xs
  have h : Bound (prepare xs w) (bound xs.length) := by
    simp only [Bound,prepare,bound,List.length_nil]
    omega
  unfold execute budget
  dsimp only
  refine Nat.add_le_add (Nat.add_le_add (by rw [hw]) ?_) (Form.cost (next_bound _ _ h _) _ _)
  exact (rounds_bound c _ h _).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _)

#print axioms execute
#print axioms polynomial
#print axioms clock
end Code
end Study003.Bounded
