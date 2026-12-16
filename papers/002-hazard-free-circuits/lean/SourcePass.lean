import SourceProbe

/-! Copy the source in topological order, recording both polarities of
every line. The charge includes one visit per source line, all sequential
lookups in the two tables and the final lookup of the positive root. -/
namespace Hazard.Build.Direct.Flat
open Emit Recolor Fast Public

variable {n : ℕ}

def passage (a : Library n) :
    Mem (Fin n) → Mem (Fin n) → (Mem (Fin n) × List Ids) × ℕ
  | [],s => ((s,[]),0)
  | op::src,s =>
    let z := passage a src s
    let x := line a z.1.2 false op
    let y := line a z.1.2 true op
    let v := x.1 z.1.1
    let w := y.1 v.1
    ((w.1,(v.2,w.2)::z.1.2),z.2+(1+x.2+y.2))

theorem passage_eq (f : Fin n → Bool → Bill (Fin n)) (src s : Mem (Fin n)) :
    (passage (bank f) src s).1 = populate (fun i a => (f i a).1) src s ∧
    (passage (bank f) src s).1.2.length = src.length := by
  induction src with
  | nil => exact ⟨rfl,rfl⟩
  | cons op src ih =>
    rw [passage,populate,← ih.1]
    simp only [line_eq,List.length_cons,ih.2]
    exact ⟨rfl,trivial⟩

def rowPrice (n m : ℕ) := 1+2*(n+1+2*(m+1))

theorem passage_cost (f : Fin n → Bool → Bill (Fin n)) (src s : Mem (Fin n)) (m : ℕ)
    (bound : src.length ≤ m) :
    (passage (bank f) src s).2 ≤ src.length * rowPrice n m := by
  induction src with
  | nil => simp [passage]
  | cons op src ih =>
    have h := (passage_eq f src s).2
    have H (v : Bool) := line_le f (passage (bank f) src s).1.2 v op
    rw [passage,List.length_cons,Nat.succ_mul]
    refine Nat.add_le_add (ih (by simpa using Nat.le_of_succ_le bound)) ?_
    have := H false
    have := H true
    rw [List.length_cons] at bound
    unfold rowPrice
    omega

def passCost (n m : ℕ) := m * rowPrice n m + (m+1)

def copyJob (src : Mem (Fin n)) (f : Fin n → Bool → Bill (Fin n)) : Work (Fin n) := fun s =>
  let a := bank f
  let z := passage a src s
  let r := recall (I:=Fin n) z.1.2 0 true
  (r.1 z.1.1, (a.map fun j => j.1.2+j.2.2).sum + (z.2+r.2))

theorem copy_spec (src : Mem (Fin n)) (f : Fin n → Bool → Bill (Fin n)) (s : Mem (Fin n)) :
    (copyJob src f s).1 = (prepareCopy src f).1 s ∧
    (copyJob src f s).2 ≤ (prepareCopy src f).2 + passCost n src.length := by
  obtain ⟨eq,len⟩ := passage_eq f src s
  constructor
  · simp only [copyJob,recall_eq,copy_gen,replicateNet,eq]
  · have H := (seek_eq (passage (bank f) src s).1.2 0).2
    rw [len] at H
    exact Nat.add_le_add_left (Nat.add_le_add (passage_cost f src s _ le_rfl) H) _

#print axioms copy_spec

end Hazard.Build.Direct.Flat
