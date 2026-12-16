import Visits

/-!
Input and output interfaces for the constructive synthesis. Source
instructions are in reverse topological order, with backward distances
starting at zero. The expression version uses the verified Emit traversal.
That traversal counts label comparisons, not the cost of tree equality.
-/
namespace Hazard.Build
open Emit

variable {I : Type} {n k b : ℕ}

theorem graph_number (eq : Circuit I → Circuit I → Bool)
    (honest : ∀ x y, eq x y = true ↔ x = y)
    (s : Table I) (ho : ordered s) : graph (number eq s).1 = s := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    have get (t) (ht : t ∈ s) : nodeAt s (lookup eq t s) = t := by
      have h := lookup_at eq honest id t s ht
      simp only [List.map_id,id_eq] at h
      rw [nodeAt,h]
      rfl
    simp only [number,graph,ih ho.2]
    congr 1
    cases x with
    | con | inp => rfl
    | neg x => rw [write,buildOp,get x ho.1]
    | gate _ x y => rw [write,buildOp,get x ho.1.1,get y ho.1.2]

theorem source_roundtrip (eq : Circuit I → Circuit I → Bool)
    (honest : ∀ x y, eq x y = true ↔ x = y) (x : Circuit I) :
    source (Emit.compile eq x).1 = x := by
  have h := schedule_ok eq honest x [] trivial (by simp)
  have f := h.first (by simp)
  unfold source Emit.compile
  dsimp only
  rw [graph_number eq honest _ h.ok]
  unfold nodeAt
  have hh : (schedule eq x []).1[0]? = some x := by
    revert f
    cases (schedule eq x []).1 <;> exact id
  rw [hh]
  rfl

def transform (s : Schedule n k b) (kit : Kit n b) (e : Circuit (Fin n)) :=
  produce s kit (Emit.compile same e).1

def program (s : Schedule n k b) (kit : Kit n b) (e : Circuit (Fin n)) :=
  Emit.compile same (transform s kit e).net

/-- An executable compiler from circuits to numbered programs, with
all three cost ledgers and exact behavior on every k-partial word.
The public data are chosen for the input length and budget before
the source circuit is given. -/
theorem pipeline :
    ∃ d : ℕ, ∀ n k : ℕ, ∀ (hk : 1 ≤ k) (hn : k ≤ n),
      let s := (Tables.scheduleFor n k hk hn).val
      let kit := concreteKit (Packing.enough n)
      ∀ e : Circuit (Fin n),
        let out := transform s kit e
        let code := program s kit e
        let budget := 2^(d*k)*(n+1)^d*(e.size+1)
        Safe k e.eval out.net ∧ out.cost ≤ budget ∧
          out.net.size ≤ budget ∧ allowance s kit (Emit.compile same e).1 ≤ budget ∧
          valid code.1 ∧ code.1.length ≤ budget ∧
          (Emit.compile same e).2 ≤ 2*e.size^2+e.size+1 ∧
          code.2 ≤ 2*budget^2+budget+1 ∧
          ∀ w : Word (Fin n), (stars w).card ≤ k → ∀ v : Bool,
            signal code.1 w = some v ↔ ∀ x, Ext w x → e.eval x = v := by
  obtain ⟨d,h⟩ := transition_bound
  refine ⟨d,fun n k hk hn => ?_⟩
  let s := (Tables.scheduleFor n k hk hn).val
  let kit := concreteKit (Packing.enough n)
  have main := h n k hk hn
  refine fun e => ?_
  obtain ⟨_,len,readCost,_⟩ := serialize e
  obtain ⟨safe,cost,size,visits⟩ := main (Emit.compile same e).1
  rw [source_roundtrip same same_spec e] at safe
  obtain ⟨legal,length,writeCost,run⟩ := serialize (transform s kit e).net
  have le := Nat.mul_le_mul_left (2^(d*k)*(n+1)^d) (Nat.add_le_add_right len 1)
  have limit := size.trans le
  refine ⟨safe,cost.trans le,limit,visits.trans le,legal,length.trans limit,readCost,?_,?_⟩
  · exact writeCost.trans (Nat.add_le_add_right (Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left limit _)) limit) _)
  · intro w hw v
    exact (congrArg (fun y => y = some v) (run w) ▸ (safe.2 w hw v) :
      signal (Emit.compile same (transform s kit e).net).1 w = some v ↔ _)

#print axioms source_roundtrip
#print axioms pipeline
end Hazard.Build
