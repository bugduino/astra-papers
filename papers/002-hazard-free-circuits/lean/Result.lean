import Pipeline

/-!
The source and output are lists of numbered instructions. The only
parameters besides the source are n and k. Every table is generated
from them. The work bounds here refer to specified operations, not
to an implementation of those operations on a bit machine.
-/
namespace Hazard.Build
open Emit
variable {n k : ℕ}

def compileDAG (n k : ℕ) (hk : 1 ≤ k) (hn : k ≤ n) (src : List (Op (Fin n))) :=
  let s := (Tables.scheduleFor n k hk hn).val
  let kit := concreteKit (Packing.enough n)
  Emit.compile same (produce s kit src).net

/-- All input references have the semantics of Emit. The guarantee
even applies to lists with unused entries. -/
theorem deterministic :
    ∃ d : ℕ, ∀ n k : ℕ, ∀ (hk : 1 ≤ k) (hn : k ≤ n) (src : List (Op (Fin n))),
      let p := compileDAG n k hk hn src
      let budget := 2^(d*k)*(n+1)^d*(src.length+1)
      valid p.1 ∧ p.1.length ≤ budget ∧ p.2 ≤ 2*budget^2+budget+1 ∧
      (∀ x : Fin n → Bool, signal p.1 (fun i => some (x i)) = some ((source src).eval x)) ∧
      ∀ w : Word (Fin n), (stars w).card ≤ k → ∀ v : Bool,
        signal p.1 w = some v ↔ ∀ x, Ext w x → (source src).eval x = v := by
  obtain ⟨d,h⟩ := transition_bound
  refine ⟨d,fun n k hk hn src => ?_⟩
  let s := (Tables.scheduleFor n k hk hn).val
  let kit := concreteKit (Packing.enough n)
  obtain ⟨safe,_,size,_⟩ := h n k hk hn src
  obtain ⟨legal,len,work,run⟩ := serialize (produce s kit src).net
  refine ⟨legal,len.trans size,work.trans (Nat.add_le_add_right (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size _)) size) _),?_,?_⟩
  · intro x
    exact (run _).trans ((safe.2 _ (by simp) _).mpr (by
      intro y ext
      rw [show y = x from funext (fun i => ext i _ rfl)]))
  · intro w hw v
    exact (congrArg (fun y => y = some v) (run w) ▸ (safe.2 w hw v) :
      signal (Emit.compile same (produce s kit src).net).1 w = some v ↔ _)


theorem plays {I : Type} (src : List (Op I)) (h : valid src) (w : Word I) :
    play w src = (graph src).map (fun c => c.run w) := by
  induction src with
  | nil => rfl
  | cons op src ih =>
    have len : (graph src).length = src.length := by
      clear h ih
      induction src <;> simp [graph, *]
    have get (i : ℕ) (hi : i < src.length) :
        readLine ((graph src).map (fun c => c.run w)) i = (nodeAt (graph src) i).run w := by
      have lo : i < (graph src).length := by omega
      rw [readLine,nodeAt,List.getElem?_map,List.getElem?_eq_getElem lo]
      rfl
    rw [play,ih h.2,graph,List.map_cons]
    congr 1
    cases op with
    | con | inp => rfl
    | neg p => rw [step,get p h.1,buildOp,Circuit.run]
    | gate b p q => rw [step,get p h.1.1,get q h.1.2,buildOp,Circuit.run]

theorem complete_run {I : Type} (c : Circuit I) (x : I → Bool) :
    c.run (fun i => some (x i)) = some (c.eval x) := by
  induction c with
  | con | inp => rfl
  | neg a ih => rw [Circuit.run,ih]; rfl
  | gate b p q ih jh =>
    rw [Circuit.run,ih,jh,Circuit.eval]
    cases b <;> cases p.eval x <;> cases q.eval x <;> rfl

theorem signal_in {I : Type} (src : List (Op I)) (h : valid src) (ne : src ≠ []) (x : I → Bool) :
    signal src (fun i => some (x i)) = some ((source src).eval x) := by
  rw [← complete_run,signal,plays src h]
  cases src with
  | nil => contradiction
  | cons => rfl

/-- Both sides of the comparison are interpreted by the same numbered
instruction evaluator. The input must have a designated output gate. -/
theorem numbered :
    ∃ d : ℕ, ∀ n k : ℕ, ∀ (hk : 1 ≤ k) (hn : k ≤ n) (src : List (Op (Fin n))),
      valid src → src ≠ [] →
      let dst := (compileDAG n k hk hn src).1
      valid dst ∧ dst.length ≤ 2^(d*k)*(n+1)^d*(src.length+1) ∧
      (∀ x : Fin n → Bool, signal dst (fun i => some (x i)) = signal src (fun i => some (x i))) ∧
      ∀ w : Word (Fin n), (stars w).card ≤ k → ∀ v : Bool,
        signal dst w = some v ↔ ∀ x, Ext w x → signal src (fun i => some (x i)) = some v := by
  obtain ⟨d,h⟩ := deterministic
  refine ⟨d,fun n k hk hn src ok ne => ?_⟩
  obtain ⟨legal,len,_,total,partialWord⟩ := h n k hk hn src
  refine ⟨legal,len,fun x => (total x).trans (signal_in src ok ne x).symm,?_⟩
  intro w hw v
  exact (partialWord w hw v).trans (by simp only [signal_in src ok ne,Option.some.injEq])

#print axioms numbered

#print axioms compileDAG
#print axioms deterministic
end Hazard.Build
