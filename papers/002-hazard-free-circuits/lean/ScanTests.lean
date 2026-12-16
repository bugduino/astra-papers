import ScanRates

/-! Each arithmetic result comes with the cost of computing it.
The colour probes run on those same results. -/
namespace Hazard.Build.Costed.Rates
open BinaryField.Scan Resolver Fast Recolor
variable {K J : Type} {b c : ℕ} (r : Engine K J)

def probe (j : J) (e : Expr K) : Job Color :=
  let v := r.read e
  let a := r.find j v.out
  ⟨a.out,v.cost+a.cost⟩

variable [Field K]

def apart [DecidableEq K] (nodes : Slot b → K) (m : K → Expr K) (v : Bool)
    (i : Fin b) (p : Coeffs K b) :=
  let t := nodes (some (v,i))
  let a := r.read (Expr.coeff p t)
  let d := r.read (m t)
  Job.mk (decide (a.out ≠ d.out)) (a.cost+d.cost+1)

def same (old : J) (nodes : Slot b → K) (u : K × J) (_i : Fin b) (p : Coeffs K b) :=
  let a := probe r u.2 (Expr.coeff p u.1)
  let d := probe r old (Expr.coeff p (nodes none))
  Job.mk (decide (a.out = d.out)) (a.cost+d.cost+1)

def visit (old : J) (owner : Color) (nodes : Slot b → K)
    (m : K → Expr K) (msg : Bool → Fast.Report K b) (u : K × J) :=
  let a := probe r u.2 (m u.1)
  let y := entries (msg true) (same r old nodes u)
  let z := entries (msg false) (same r old nodes u)
  Job.mk (decide (a.out = owner) && y.out && z.out) (a.cost+y.cost+z.cost+3)

def run [DecidableEq K] (old : J) (owner : Color) (nodes : Slot b → K)
    (m : K → Expr K) (msg : Bool → Fast.Report K b) (order : List (K × J)) :
    Job (Bool ⊕ Option (K × J)) :=
  let a := entries (msg true) (apart r nodes m true)
  let d := entries (msg false) (apart r nodes m false)
  if a.out then
    if d.out then
      let w := firstHit (visit r old owner nodes m msg) order
      ⟨.inr w.out,a.cost+d.cost+w.cost+2⟩
    else ⟨.inl true,a.cost+d.cost+2⟩
  else ⟨.inl false,a.cost+d.cost+2⟩

variable [Evaluator K] {maps : J → K → Color} {r}
    (ok : Correct r maps c)
include ok

theorem probe_le (j : J) (e : Expr K) :
    (probe r j e).out = maps j (Evaluator.read e) ∧ (probe r j e).cost ≤ (e.size+1)*c := by
  constructor
  · simp only [probe,(ok.find _ _).1,(ok.read _).1]
  · rw [Nat.succ_mul]
    exact Nat.add_le_add (ok.read e).2 (ok.find _ _).2

theorem apart_le [DecidableEq K] (nodes : Slot b → K) (m : K → Expr K) (v : Bool)
    (i : Fin b) (p : Coeffs K b) :
    Le c (apart r nodes m v i p) (different nodes m v i p) := by
  constructor
  · simp only [apart,different,(ok.read _).1]
  · exact plus (plus (ok.read _).2 (ok.read _).2) (unit ok.pos)

theorem same_le (old : J) (nodes : Slot b → K) (u : K × J) (i : Fin b) (p : Coeffs K b) :
    Le c (same r old nodes u i p) (Resolver.compare maps old nodes u i p) := by
  constructor
  · simp only [same,Resolver.compare,(probe_le ok _ _).1]
  · simp only [same,Resolver.compare]
    have h := plus (plus (probe_le ok u.2 (Expr.coeff p u.1)).2
      (probe_le ok old (Expr.coeff p (nodes none))).2) (unit (a:=1) ok.pos)
    rw [show ∀ x y : ℕ, x+1+(y+1)+1=x+y+3 from by intros; omega] at h
    exact h

theorem visit_le (old : J) (owner : Color) (nodes : Slot b → K)
    (m : K → Expr K) (msg : Bool → Fast.Report K b) (u : K × J) :
    Le c (visit r old owner nodes m msg u) (accept maps old owner nodes m msg u) := by
  have side (v : Bool) := slot_le ok.pos (msg v) _ _ (same_le ok old nodes u)
  constructor
  · simp only [visit,accept,(probe_le ok _ _).1,(side _).1]
  · have H := plus (plus (plus (probe_le ok u.2 (m u.1)).2 (side true).2) (side false).2)
      (unit (a:=3) ok.pos)
    rw [show ∀ x y z : ℕ, x+1+y+z+3=x+y+z+4 from by intros; omega] at H
    exact H

theorem run_le [DecidableEq K] (old : J) (owner : Color) (nodes : Slot b → K)
    (m : K → Expr K) (msg : Bool → Fast.Report K b) (order : List (K × J)) :
    Le c (run r old owner nodes m msg order) (search maps old owner nodes m msg order) := by
  have side (v : Bool) := slot_le ok.pos (msg v) _ _ (apart_le ok nodes m v)
  have both := plus (side true).2 (side false).2
  have hits := hit_le ok.pos _ _ order (visit_le ok old owner nodes m msg)
  simp only [run,search,(side _).1]
  split
  · split
    · exact ⟨congrArg Sum.inr hits.1,plus (plus both hits.2) (unit ok.pos)⟩
    · exact ⟨rfl,plus both (unit ok.pos)⟩
  · exact ⟨rfl,plus both (unit ok.pos)⟩

end Hazard.Build.Costed.Rates
