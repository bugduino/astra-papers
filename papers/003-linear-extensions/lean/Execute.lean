import Programs
import Membership

/-!
Direct execution of the generated circuits. Old wires are looked up by
a single case split per link. The evaluator's denotation equals Gates.eval.
The same interpreter works for the permutation-matrix checks.
-/
namespace Study003.Work
open Tape Compiler Gates

variable {n m : ℕ}

def run : {n m : ℕ} → Circuit n m → Env n → Env m
  | _,_,.done,x => x
  | _,_,.step g tail,x => run tail (lookup (g.eval x) x)

theorem run_eq (c : Circuit n m) (x : Env n) : run c x = c.eval x := by
  induction c with
  | done => rfl
  | step g c ih =>
    rw [run,ih,lookup_eq]
    rfl

/-- Count a visit for each gate and an invocation of each lookup map
on the way to every argument. The final output is read once. -/
def evaluate : {n m : ℕ} → Circuit n m → ℕ → ℕ
  | _,_,.done,r => r+1
  | _,_,.step g tail,r => args g * r + 1 + evaluate tail (r+1)

theorem evaluate_bound (c : Circuit n m) (r : ℕ) :
    evaluate c r ≤ (m-n+1)*(2*(r+(m-n))+1) := by
  induction c generalizing r with
  | done => simp [evaluate]; omega
  | @step n m g c ih =>
    have h : args g ≤ 2 := by cases g <;> simp [args]
    have := Nat.mul_le_mul_right r h
    have hw := width_ge c
    specialize ih (r+1)
    rw [evaluate,show m-n = m-(n+1)+1 by omega,Nat.succ_mul]
    rw [show r+1+(m-(n+1)) = r+(m-(n+1)+1) by omega] at ih
    omega

def costLimit (b : ℕ) := (b+b*b+1)*(2*(1+(b+b*b))+1)

theorem check_bound (a : Verifier) {b : ℕ} (h : a.Bounded b) :
    evaluate a.test 1 ≤ costLimit b ∧
    ∀ x : Env a.witnesses, run a.test x a.index = a.check x := by
  obtain ⟨hw,_⟩ := a.gates_bound h
  refine ⟨(evaluate_bound _ 1).trans (Nat.mul_le_mul (by omega) (by omega)),fun x => ?_⟩
  rw [run_eq,Verifier.correct]

theorem check_count (a : Verifier) :
    Fintype.card {x : Env a.witnesses // run a.test x a.index = true} = a.count := by
  apply Fintype.card_congr
  exact (Equiv.refl _).subtypeEquiv (fun x => by simp [run_eq,Verifier.correct])

theorem order {U : Type} [Fintype U] (rs : Graph.Rows U) (x y : U) :
    let a := Witness.orderTest rs x y
    evaluate a.test 1 ≤ costLimit (Witness.bound (Witness.vertices rs)) ∧
    Fintype.card {w : Env a.witnesses // run a.test w a.index = true} =
      Orders.beforeCount (Witness.baseOrder rs) (.inr x) (.inr y) := by
  obtain ⟨hw,hc⟩ := Witness.order_count_bound rs x y
  exact ⟨(check_bound _ hw).1,(check_count _).trans hc⟩

theorem leaf {U : Type} [Fintype U] (rs : Graph.Rows U) (x : U) :
    let a := Witness.leafTest rs x
    evaluate a.test 1 ≤ costLimit (Witness.bound (Witness.vertices rs+1)) ∧
    Fintype.card {w : Env a.witnesses // run a.test w a.index = true} =
      Graph.leafNumber rs x := by
  obtain ⟨hw,hc⟩ := Witness.leaf_count_bound rs x
  exact ⟨(check_bound _ hw).1,(check_count _).trans hc⟩

#print axioms run
#print axioms check_bound
#print axioms order
#print axioms leaf
end Study003.Work
