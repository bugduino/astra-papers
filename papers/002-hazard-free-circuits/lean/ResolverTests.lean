import ResolverBits

/-! The two reports are checked even for fictitious transcripts.
Search stops on the first successful parameter and color map. -/
namespace Hazard.Build.Resolver
open Fast Recolor BinaryField.Scan
variable {T K J : Type} {b : ℕ}

def testAll (f : T → Job Bool) : List T → Job Bool
  | [] => ⟨true,1⟩
  | x :: xs =>
    let p := f x
    let r := testAll f xs
    ⟨p.out && r.out,p.cost+r.cost+1⟩

def firstHit (f : T → Job Bool) : List T → Job (Option T)
  | [] => ⟨none,1⟩
  | x :: xs =>
    let a := f x
    if a.out then ⟨some x,a.cost+1⟩
    else let y := firstHit f xs; ⟨y.out,a.cost+y.cost+1⟩

theorem tests (f : T → Job Bool) (xs : List T) (c : ℕ) (h : ∀ i, (f i).cost ≤ c) :
    (testAll f xs).cost ≤ Expr.loop xs.length c ∧
    (firstHit f xs).cost ≤ Expr.loop xs.length c := by
  induction xs with
  | nil => simp [testAll,firstHit,Expr.loop]
  | cons i xs ih =>
    have := h i
    simp only [testAll,firstHit,List.length_cons,Expr.loop,Nat.succ_mul] at *
    split <;> simp only <;> constructor <;> omega

theorem all_eq (f : T → Job Bool) (xs : List T) :
    (testAll f xs).out = xs.all (fun i => (f i).out) := by
  induction xs <;> simp [testAll, *]

theorem hit_eq (f : T → Job Bool) (xs : List T) :
    (firstHit f xs).out = (Menu.scan (fun i => (f i).out) xs).1 := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [firstHit, Menu.scan]
    split <;> simp [*]

def entries (x : Fast.Report K b) (p : Fin b → Coeffs K b → Job Bool) : Job Bool :=
  testAll (fun i => match x i with
    | none => ⟨true,1⟩
    | some c => p i c) (List.finRange b)

theorem entries_eq (x : Fast.Report K b) (p : Fin b → Coeffs K b → Job Bool) :
    (entries x p).out = Menu.every x (fun i c => (p i c).out) := by
  rw [entries,all_eq,Menu.every]
  apply congrArg (List.all (List.finRange b))
  funext i
  cases x i <;> rfl

theorem entries_le (x : Fast.Report K b) (p : Fin b → Coeffs K b → Job Bool)
    (c : ℕ) (h : ∀ i a, (p i a).cost ≤ c) :
    (entries x p).cost ≤ Expr.loop b (c+1) := by
  unfold entries
  refine (tests _ _ _ ?_).1.trans (Expr.loop_mono List.length_finRange.le le_rfl)
  intro i
  cases x i with
  | none => exact Nat.succ_pos _
  | some a => exact (h i a).trans (Nat.le_succ _)

variable [Field K] [DecidableEq K] [Evaluator K]

def different (nodes : Slot b → K) (m : K → Expr K) (v : Bool)
    (i : Fin b) (c : Coeffs K b) : Job Bool :=
  let t := nodes (some (v,i))
  let a := Expr.coeff c t
  let d := m t
  ⟨decide ((Evaluator.read a) ≠ (Evaluator.read d)),a.size+d.size+1⟩

def compare (maps : J → K → Color) (old : J) (nodes : Slot b → K)
    (u : K × J) (_i : Fin b) (c : Coeffs K b) : Job Bool :=
  let a := Expr.coeff c u.1
  let d := Expr.coeff c (nodes none)
  ⟨decide (maps u.2 (Evaluator.read a) = maps old (Evaluator.read d)),a.size+d.size+3⟩

def accept (maps : J → K → Color) (old : J) (owner : Color) (nodes : Slot b → K)
    (m : K → Expr K) (msg : Bool → Fast.Report K b) (u : K × J) : Job Bool :=
  let a := m u.1
  let y := entries (msg true) (compare maps old nodes u)
  let z := entries (msg false) (compare maps old nodes u)
  ⟨decide (maps u.2 (Evaluator.read a) = owner) && y.out && z.out,a.size+y.cost+z.cost+4⟩

def search (maps : J → K → Color) (old : J) (owner : Color) (nodes : Slot b → K)
    (m : K → Expr K) (msg : Bool → Fast.Report K b) (order : List (K × J)) :
    Job (Bool ⊕ Option (K × J)) :=
  let a := entries (msg true) (different nodes m true)
  let d := entries (msg false) (different nodes m false)
  if a.out then
    if d.out then
      let r := firstHit (accept maps old owner nodes m msg) order
      ⟨.inr r.out,a.cost+d.cost+r.cost+2⟩
    else ⟨.inl true,a.cost+d.cost+2⟩
  else ⟨.inl false,a.cost+d.cost+2⟩

theorem search_eq (maps : J → K → Color) (old : J) (owner : Color) (nodes : Slot b → K)
    (m : K → Expr K) (msg : Bool → Fast.Report K b) (order : List (K × J)) :
    (search maps old owner nodes m msg order).out =
      (Public.choose maps old owner nodes (Expr.eval ∘ m) msg order).1 := by
  simp only [search,entries_eq,different,hit_eq,accept,compare,Expr.coeff_eq,
    Public.choose,Function.comp_apply,Evaluator.sound]
  split <;> first | rfl | split <;> rfl



end Hazard.Build.Resolver
