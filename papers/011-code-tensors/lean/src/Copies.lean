import Purity
noncomputable section
namespace Candidate.Mask
open Finset
open scoped ComplexConjugate
variable {X Y Q : Type} [Fintype X] [Fintype Y] [Fintype Q] [DecidableEq Q] {n : ℕ}

abbrev labels (Q : Type) (n : ℕ) := Fin n → Q
abbrev sample (Q : Type) (n : ℕ) := Fin n → Q → Fin 5

def push {D : Type} (a : D) (b : Fin n → D) : Fin (n+1) → D :=
  Fin.cons (α := fun _ => D) a b

def batch (p : Law) : (n : ℕ) → sample Q n → (labels Q n → ℂ) → ℂ
  | 0, _, x => x default
  | n+1, ω, x => read p (ω 0) (fun a =>
      batch p n (fun i => ω i.succ) (fun b => x (push a b)))

def sampleProb (p : Law) (ω : sample Q n) : ℝ := ∏ i, prob p (ω i)

variable (p : Law)

omit [DecidableEq Q] in
theorem sampleProb_push (h : Q → Fin 5) (t : sample Q n) :
    sampleProb p (push h t) = prob p h * sampleProb p t := by
  simp [sampleProb,Fin.prod_univ_succ,push]

omit [DecidableEq Q] in
theorem batch_push (h : Q → Fin 5) (t : sample Q n) (x : labels Q (n+1) → ℂ) :
    batch p (n+1) (push h t) x =
      read p h (fun a => batch p n t (fun b => x (push a b))) := by
  simp [batch,push]

theorem sum_push {D E : Type} [Fintype D] [AddCommMonoid E] (f : (Fin (n+1) → D) → E) :
    ∑ w, f w = ∑ h, ∑ t, f (push h t) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ => D)) f,Fintype.sum_prod_type]
  rfl

theorem batch_unit (n : ℕ) : ∑ ω : sample Q n, sampleProb p ω = 1 := by
  induction n with
  | zero => simp [sampleProb]
  | succ n ih =>
    rw [sum_push]
    simp_rw [sampleProb_push, ← mul_sum, ih, mul_one]
    exact total p

abbrev Block (X Y Q : Type) (n : ℕ) := X → Y → labels Q n → ℂ
def slice (M : Block X Y Q (n+1)) (a : Q) : Block X Y Q n :=
  fun i j b => M i j (push a b)

def leftMove (M : Block X Y Q (n+1)) : Block (X × Q) Y Q n :=
  fun i j b => M i.1 j (push i.2 b)

def rightMove (M : Block X Y Q (n+1)) : Block X (Y × Q) Q n :=
  fun i j b => M i j.1 (push j.2 b)

def energy (M : Block X Y Q n) : ℝ :=
  ∑ i, ∑ j, ∑ a, ‖M i j a‖^2

omit [DecidableEq Q] in
theorem energy_slices (M : Block X Y Q (n+1)) : ∑ a, energy (slice M a) = energy M := by
  simp only [energy,slice]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl fun j _ => (sum_push (n := n) (fun b => ‖M i j b‖^2)).symm

omit [DecidableEq Q] in
theorem energy_moves (M : Block X Y Q (n+1)) :
    energy (leftMove M) = energy M ∧ energy (rightMove M) = energy M := by
  simp only [energy,leftMove,rightMove,Fintype.sum_prod_type]
  constructor
  · apply sum_congr rfl
    intro i _
    rw [sum_comm]
    exact sum_congr rfl fun j _ => (sum_push (n := n) (fun b => ‖M i j b‖^2)).symm
  · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => (sum_push (n := n) (fun b => ‖M i j b‖^2)).symm

end Candidate.Mask
