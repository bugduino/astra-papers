import Families

/-!
Structural work of circuit generation. A cost is measured in constructor
visits, table probes and machine-word operations. Traversing a circuit to
append another one visits every previous gate. Closures representing wire
numbers carry a cost per invocation: composing two maps adds their costs.
We count both trees of every binary operation, including repeated uses.
The accounting here is for producing circuits, never for enumerating
assignments. It does not assert a bit-time simulation of Lean's runtime.
-/
namespace Study003.Work
open Tape Compiler Gates Witness Witness.Tree
variable {I : Type} {n m k : ℕ}

/-- Visits made when calling the old-wire map returned by Tree.build. -/
def old : Witness.Tree I → ℕ
  | .var _ | .const _ => 1
  | .inv x => old x + 1
  | .both x y => old x + old y + 1

theorem old_bound (x : Witness.Tree I) : old x ≤ 2*x.size + 1 := by
  induction x <;> simp only [old,size] <;> omega

/-- Count Tree.build, charging one visit per tree node and per node of
every circuit copied by join. For a conjunction the right subtree
reads through the left subtree's map. Its own map is called once to
adjust the index of the left root. -/
def tree (r : ℕ) : Witness.Tree I → ℕ
  | .var _ => 1 + r
  | .const _ => 1
  | .inv x => tree r x + (x.size+1) + 1
  | .both x y =>
    tree r x + tree (r + old x) y + (x.size+1) + (y.size+1) + old y + 1

def treeLimit (r b : ℕ) := (2*b+1)*(r+4*(b+1))

theorem tree_bound (x : Witness.Tree I) (r : ℕ) : tree r x ≤ treeLimit r x.size := by
  unfold treeLimit
  induction x generalizing r with
  | var | const => simp only [tree,size]; omega
  | inv x ih =>
    rw [tree,size]
    specialize ih r
    nlinarith
  | both x y i j =>
    rw [tree,size]
    specialize i r
    specialize j (r+old x)
    have h := old_bound x
    have g := old_bound y
    have := Nat.mul_le_mul_left (2*y.size+1) h
    nlinarith

theorem tree_mono {r s b c : ℕ} (h : r ≤ s) (g : b ≤ c) :
    treeLimit r b ≤ treeLimit s c :=
  Nat.mul_le_mul (by omega) (by omega)

/-- Costs of constructing a layer and invoking either returned map. -/
structure Cost where
  make : ℕ
  read : ℕ

def layerGates : (m : ℕ) → (Fin m → Witness.Tree I) → ℕ
  | 0,_ => 0
  | m+1,ts => layerGates m (fun i => ts i.succ) + (ts 0).size

theorem layer_width (ts : Fin m → Witness.Tree I) (r : I → Fin n) :
    (layer m ts r).width = n + layerGates m ts := by
  induction m with
  | zero => simp [layer,layerGates]
  | succ m ih => simp only [layer,layerGates,build_size,ih,add_assoc]

theorem layer_gates_le (ts : Fin m → Witness.Tree I) (b : ℕ)
    (h : ∀ i, (ts i).size ≤ b) : layerGates m ts ≤ m*b := by
  induction m with
  | zero => simp [layerGates]
  | succ m ih =>
    rw [layerGates,Nat.succ_mul]
    exact Nat.add_le_add (ih _ (fun i => h i.succ)) (h 0)

/-- The extra charge d covers generation of the requested formula from
its index. Each tail passed to the recursive call adds a successor to
each of its m index lookups. The left argument of join is the entire
layer already built, with the exact gate count given by layer_width. -/
def layerWork (d r : ℕ) : (m : ℕ) → (Fin m → Witness.Tree I) → Cost
  | 0,_ => ⟨1,1⟩
  | m+1,ts =>
    let t := layerWork d r m (fun i => ts i.succ)
    let x := ts 0
    ⟨t.make + d + (m+1) + tree (t.read+r) x +
      (layerGates m (fun i => ts i.succ) + 1) + 1,
      t.read + old x + 1⟩

def mapLimit (m b : ℕ) := 1 + m*(2*b+2)
def unitLimit (d r m b : ℕ) :=
  d + (m+1) + treeLimit (mapLimit m b + r) b + (m*b + 1) + 1
def layerLimit (d r m b : ℕ) := 1 + m * unitLimit d r m b

theorem map_mono {m l b : ℕ} (h : m ≤ l) : mapLimit m b ≤ mapLimit l b :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem layer_bound (d r b : ℕ) (ts : Fin m → Witness.Tree I)
    (h : ∀ i, (ts i).size ≤ b) :
    (layerWork d r m ts).make ≤ layerLimit d r m b ∧
    (layerWork d r m ts).read ≤ mapLimit m b := by
  have aux (l : ℕ) (hl : m ≤ l) :
      (layerWork d r m ts).make ≤ 1 + m * unitLimit d r l b ∧
      (layerWork d r m ts).read ≤ mapLimit m b := by
    induction m with
    | zero => simp [layerWork,mapLimit]
    | succ m ih =>
      have hm : m ≤ l := by omega
      obtain ⟨hi,hj⟩ := ih (fun i => ts i.succ) (fun i => h i.succ) hm
      have ht := (tree_bound (ts 0)
          ((layerWork d r m (fun i => ts i.succ)).read+r)).trans
        (tree_mono (Nat.add_le_add_right (hj.trans (map_mono hm)) r) (h 0))
      have hw := layer_gates_le (fun i : Fin m => ts i.succ) b
        (fun i => h i.succ)
      have hm' := Nat.mul_le_mul_right b hm
      have ho := old_bound (ts 0)
      have hx := h 0
      rw [layerWork,Nat.succ_mul]
      dsimp only
      constructor
      · unfold unitLimit at *
        omega
      · unfold mapLimit at *
        rw [Nat.succ_mul]
        omega
  exact aux m le_rfl

/-- Number of applications of the wire map in rename. -/
def args : Op n → ℕ
  | .const _ => 0
  | .neg _ => 1
  | .conj _ _ => 2

/-- Count each node of embed. Charge both inputs of an AND independently.
Passing through a shift adds one visit to each later wire lookup. -/
def embedding : {n m : ℕ} → Circuit n m → ℕ → Cost
  | _,_,.done,r => ⟨1,r⟩
  | _,_,.step g p,r =>
    let t := embedding p (r+1)
    ⟨t.make + args g * r + 2,t.read⟩

theorem embedding_bound (p : Circuit n m) (r : ℕ) :
    (embedding p r).make ≤ 1 + (m-n)*(2*(r+(m-n))+2) ∧
    (embedding p r).read = r + (m-n) := by
  induction p generalizing r with
  | done => simp [embedding]
  | @step n m g p ih =>
    obtain ⟨h,h'⟩ := ih (r+1)
    have hw := width_ge p
    have hg : args g ≤ 2 := by cases g <;> simp [args]
    have := Nat.mul_le_mul_right r hg
    rw [embedding,show m-n = (m-(n+1))+1 by omega,Nat.succ_mul]
    rw [show r+1+(m-(n+1)) = r+(m-(n+1)+1) by omega] at h
    dsimp only
    omega

/-- Visiting the left operand in join, including the terminating node. -/
def copies : {n m : ℕ} → Circuit n m → ℕ
  | _,_,.done => 1
  | _,_,.step _ p => copies p + 1

theorem copies_eq (p : Circuit n m) : copies p = m-n+1 := by
  induction p with
  | done => simp [copies]
  | step g p ih =>
    have := width_ge p
    rw [copies,ih]
    omega

/-- The initial and transition plans are built once. Each iteration
uses embed on the transition, joins to the accumulated circuit and
composes two read maps. The final output needs one more lookup. -/
def clockWork (a : Plan n m) (b : Plan m m) (fa fb : Cost) : ℕ → Cost
  | 0 => ⟨fa.make+fb.make+1,fa.read⟩
  | t+1 =>
    let p := clockWork a b fa fb t
    let u := embedding b.circuit p.read
    ⟨p.make + u.make + copies (clock a b t).circuit + 1, u.read + fb.read + 1⟩

def lookupLimit (r b t : ℕ) := r + t * (b+r+1)
def tickLimit (r b t : ℕ) :=
  1 + b*(2*(lookupLimit r b t + b)+2) + (b + t*b + 1) + 1

theorem clock_bound (a : Plan n m) (b : Plan m m) (fa fb : Cost) (t r l : ℕ)
    (ha : fa.read ≤ r) (hb : fb.read ≤ r) (hw : a.width ≤ l) (hv : b.width ≤ l) :
    let u := clockWork a b fa fb t
    u.make + u.read ≤ fa.make + fb.make + 1 + t * tickLimit r l t + lookupLimit r l t := by
  have aux (i : ℕ) (hi : i ≤ t) :
      (clockWork a b fa fb i).make ≤ fa.make+fb.make+1 + i * tickLimit r l t ∧
      (clockWork a b fa fb i).read ≤ lookupLimit r l i := by
    induction i with
    | zero => simpa [clockWork,lookupLimit]
    | succ i ih =>
      have hit : i ≤ t := by omega
      obtain ⟨hu,hr⟩ := ih hit
      obtain ⟨hm,he⟩ := embedding_bound b.circuit (clockWork a b fa fb i).read
      have h' : (clockWork a b fa fb i).read ≤ lookupLimit r l t := hr.trans
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ hit) _)
      have h₁ : b.width-m ≤ l := by omega
      have h₂ := Nat.mul_le_mul h₁ (show
        2*((clockWork a b fa fb i).read+(b.width-m))+2 ≤
        2*(lookupLimit r l t + l)+2 by omega)
      have h₃ := Nat.mul_le_mul hit h₁
      rw [clockWork,Nat.succ_mul]
      dsimp only
      rw [copies_eq,clock_width]
      constructor
      · unfold tickLimit at *
        omega
      · unfold lookupLimit at *
        rw [Nat.succ_mul]
        omega
  exact Nat.add_le_add (aux t le_rfl).1 (aux t le_rfl).2

#print axioms layer_bound
#print axioms clock_bound
end Study003.Work
