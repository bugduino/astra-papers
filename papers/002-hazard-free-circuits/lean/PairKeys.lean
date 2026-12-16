import PairLevels
import PairStartup

/-! States carry two bounded counters and a table indexed by blocks.
The names in the table may use any uniformly comparable encoding. -/
namespace Hazard.Machine
open Cell Build Emit Build.Direct Hazard.Fast

def budget {k : ℕ} (a : Counter k) := Cell.pair (index (a false)) (index (a true))

def state {m k : ℕ} {C : Type} (e : C → Cell) (x : Key (Fin m) C k) :=
  prod (vector e) budget x

variable {I : Type} {t : Task I} {m n k : I → ℕ} {C : I → Type} {e : ∀ i, C i → Cell}
    {x : ∀ i, Key (Fin (m i)) (C i) (k i)}

theorem Checks.budget (h : Fits t k) : Checks t (fun i => Machine.budget (k:=k i)) := by
  intro J s a x y u v
  have P := Checks.index (h.plus (.const 1)) a (fun j => x j false) (fun j => y j false) u.fst v.fst
  have Q := Checks.index (h.plus (.const 1)) a (fun j => x j true) (fun j => y j true) u.snd v.snd
  apply (P.and Q).cast
  intro j
  apply congrArg Cell.flag
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun z => funext (fun b => by cases b; exact z.1; exact z.2),
    fun z => ⟨congrFun z _,congrFun z _⟩⟩

theorem Checks.state [∀ i, DecidableEq (C i)] (h : Checks t e) (l : Count t m) (b : Fits t k) :
    Checks t (fun i => Machine.state (m:=m i) (k:=k i) (e i)) :=
  Checks.product (t:=t) (e:=fun i => Machine.vector (m:=m i) (e i)) (d:=fun i => Machine.budget (k:=k i)) (h.vector l) (Checks.budget b)

theorem Runs.budgetAt {z : ∀ i, Counter (k i)}
    (h : Runs t (fun i => budget (z i))) (s : Bool) : Runs t (fun i => num ((z i s).val)) := by
  cases s
  · exact h.fst
  · exact h.snd

theorem Runs.lower {z : ∀ i, Counter (k i)}
    (h : Runs t (fun i => budget (z i))) (s : Bool) :
    Runs t (fun i => budget (decrease (z i) s)) := by
  have E (v : ℕ) : (num v).right = num (v-1) := by cases v <;> simp [right]
  cases s
  · exact (h.fst.snd.both h.snd).cast fun i => by simp [budget,index,decrease,after,remaining,left,right]; exact E _
  · exact (h.fst.both h.snd.snd).cast fun i => by simp [budget,index,decrease,after,remaining,left,right]; exact E _

theorem Runs.getColor (h : Runs t (fun i => state (e i) (x i))) {j : ∀ i, Fin (m i)}
    (u : Count t (fun i => (j i).val)) :
    Runs t (fun i => e i ((x i).1 (j i))) :=
  h.fst.atIndex (f:=fun i a => e i ((x i).1 a)) (j:=j) u

theorem Runs.child {block : ∀ i, Fin (n i) → Fin (m i)} {p : ∀ i, Fin (n i)}
    {new : ∀ i, C i} (l : Count t m) (h : Runs t (fun i => state (e i) (x i)))
    (u : Count t (fun i => (block i (p i)).val)) (s : Bool) (z : Runs t (fun i => e i (new i))) :
    Runs t (fun i => state (e i) (Build.child (block i) (x i) s (p i) (new i))) := by
  have v := Runs.put (f:=fun i a => e i ((x i).1 a)) h.fst l (fun i => block i (p i)) u z
  have w := Runs.lower (z:=fun i => (x i).2) h.snd s
  apply (v.both w).cast
  intro i
  apply congrArg (fun c => Cell.pair (array c) (budget (decrease (x i).2 s)))
  funext j
  by_cases eq : j = block i (p i)
  · subst j; simp [Build.child]
  · simp [Build.child,Function.update_of_ne eq]

#print axioms Runs.child

end Hazard.Machine
