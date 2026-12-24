import Policy

noncomputable section
namespace Candidate.Mask
open Finset
open scoped ComplexConjugate Classical
variable {Q A : Type} [Fintype Q] [Fintype A] {n : ℕ}

abbrev Input (Q A : Type) (n : ℕ) := A → labels Q n → ℂ

def bare (x : Input Q A n) (p : labels Q n × A) := x p.2 p.1

def deferRow (x : Input Q A (n+1)) : Input Q (Q × A) n :=
  fun p t => x p.2 (push p.1 t)

def plain (p : Law) : Plan Q n := fun ω i a => draw p (ω i a)

def branch (p : Law) (v : Plan Q n) (x : Input Q A n) (w : sample Q n × A) :=
  (Real.sqrt (sampleProb p w.1) : ℂ) * consume (v w.1) (x w.2)

def restore {D : Type} (x : sample Q (n+1) × A → D) (p : sample Q n × ((Q → Fin 5) × A)) :=
  x (push p.2.1 p.1,p.2.2)

section
variable [DecidableEq Q]

theorem restore_cross (x y : sample Q (n+1) × A → ℂ) :
    cross (restore x) (restore y) = cross x y := by
  simp only [cross,Fintype.sum_prod_type,restore]
  conv_rhs => rw [sum_push,sum_comm]

theorem restore_mass (x : sample Q (n+1) × A → ℂ) :
    mass (restore x) = mass x := by
  apply Complex.ofReal_injective
  rw [← cross_self,← cross_self,restore_cross]

end

theorem defer_cross (x y : Input Q A (n+1)) :
    cross (bare (deferRow x)) (bare (deferRow y)) = cross (bare x) (bare y) := by
  simp only [cross,Fintype.sum_prod_type,bare,deferRow]
  conv_rhs => rw [sum_push,sum_comm]

theorem defer_mass (x : Input Q A (n+1)) : mass (bare (deferRow x)) = mass (bare x) := by
  apply Complex.ofReal_injective
  rw [← cross_self,← cross_self,defer_cross]

variable (p : Law)

theorem consume_plain (ω : sample Q n) (f : labels Q n → ℂ) :
    consume (plain p ω) f = batch p n ω f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [consume,batch,read,cross]
    exact sum_congr rfl fun a _ => congrArg (conj (draw p (ω 0 a)) * ·)
      (ih (tail ω) (fun b => f (push a b)))

section
variable [DecidableEq Q]

theorem branch_zero (x y : Input Q A 0) (v w : Plan Q 0) :
    cross (branch p v x) (branch p w y) = cross (bare x) (bare y) := by
  simp [cross,Fintype.sum_prod_type,branch,bare,sampleProb,consume]

theorem branch_mass_zero (x : Input Q A 0) (v : Plan Q 0) :
    mass (branch p v x) = mass (bare x) := by
  apply Complex.ofReal_injective
  rw [← cross_self,← cross_self,branch_zero]

end

omit [Fintype A] in
theorem grow (v : Plan Q n) (x : Input Q A (n+1))
    (h : sample Q n) (ω : Q → Fin 5) (a : A) (z : Q → ℂ) :
    (Real.sqrt (prob p ω) : ℂ) * cross z (fun i => branch p v (deferRow x) (h,i,a)) =
      (Real.sqrt (sampleProb p (push ω h)) : ℂ) * consume (push z (v h)) (x a) := by
  rw [sampleProb_push,Real.sqrt_mul (prob_nn p ω),Complex.ofReal_mul,consume,tail_push]
  simp only [branch,deferRow,cross,push,Fin.cons_zero,mul_sum]
  exact sum_congr rfl fun _ _ => by unfold deferRow push; ring

variable [DecidableEq Q]

theorem plain_step (x : Input Q A (n+1)) :
    (stepDraw p).run (branch p (plain p) (deferRow x)) = restore (branch p (plain p) x) := by
  funext t
  obtain ⟨h,ω,a⟩ := t
  simp only [stepDraw,Draw.history,Draw.tensor,sparse_contraction]
  have E : plain p (push ω h) = push (fun i => draw p (ω i)) (plain p h) := by
    funext j i
    refine Fin.cases ?_ (fun k => ?_) j <;> simp [plain,push]
  rw [restore,branch,E]
  exact grow p (plain p) x h ω a (fun i => draw p (ω i))

theorem plan_step (x : Input Q A (n+1)) (v : Plan Q n)
    (D : sample Q n → Q × Q → ℂ) (hp : ∀ h, Letter.IsProj (D h)) :
    (stepDraw p).run ((Reject.history (fun k => Letter.projector (D k) (hp k))).keep
      (branch p v (deferRow x))) = restore (branch p (appendDraw p v D) x) := by
  funext t
  obtain ⟨h,ω,a⟩ := t
  rw [step_eval,restore,branch,appendDraw,tail_push]
  simp only [push,Fin.cons_zero]
  exact grow p v x h ω a (adjusted p (D h) ω)

end Candidate.Mask
