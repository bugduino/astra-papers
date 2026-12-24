import Copies

/-! Product contraction on any chosen group of stationary positions.
Coordinates outside the group are evaluated at a dummy letter. The
factorization lemma requires only independence of the dummy positions. -/
noncomputable section
namespace Candidate.Mask
open Finset
open scoped ComplexConjugate Classical
variable {Q : Type} [Fintype Q] {n : ℕ}

abbrev Bra (Q : Type) (n : ℕ) := Fin n → Q → ℂ

def tail {D : Type} (x : Fin (n+1) → D) (i : Fin n) := x i.succ

def localOn (s : Fin n → Prop) (f : labels Q n → ℂ) : Prop :=
  ∀ x y, (∀ i, s i → x i = y i) → f x = f y

def part (q : Q) : {n : ℕ} → (Fin n → Prop) → Bra Q n → (labels Q n → ℂ) → ℂ
  | 0, _, _, f => f default
  | _+1,s,z,f =>
    if s 0 then cross (z 0) (fun a => part q (tail s) (tail z) (fun b => f (push a b)))
    else part q (tail s) (tail z) (fun b => f (push q b))

def consume : {n : ℕ} → Bra Q n → (labels Q n → ℂ) → ℂ
  | 0, _, f => f default
  | _+1,z,f => cross (z 0) (fun a => consume (tail z) (fun b => f (push a b)))

theorem consume_formula (z : Bra Q n) (f : labels Q n → ℂ) :
    consume z f = ∑ x, (∏ i, conj (z i (x i))) * f x := by
  induction n with
  | zero => simp [consume]
  | succ n ih =>
    rw [consume,sum_push,cross]
    apply sum_congr rfl
    intro a _
    rw [ih,mul_sum]
    simp [Fin.prod_univ_succ,push,tail,mul_assoc]

omit [Fintype Q] in
theorem local_tail {s : Fin (n+1) → Prop} {f : labels Q (n+1) → ℂ} (h : localOn s f)
    (a : Q) : localOn (tail s) (fun b => f (push a b)) := by
  intro b c e
  apply h
  intro i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [push]
  · simpa [push,tail] using e k

omit [Fintype Q] in
theorem local_off {s : Fin (n+1) → Prop} {f : labels Q (n+1) → ℂ} (h : localOn s f)
    (h0 : ¬ s 0) (a q : Q) : (fun b => f (push a b)) = fun b => f (push q b) := by
  funext b
  apply h
  intro i
  refine Fin.cases ?_ (fun k => ?_) i
  · exact fun he => False.elim (h0 he)
  · simp [push]

theorem consume_product (q : Q) (z : Bra Q n) (s : Fin n → Prop)
    (f g : labels Q n → ℂ) (hf : localOn s f) (hg : localOn (fun i => ¬s i) g) :
    consume z (fun b => f b * g b) =
      part q s z f * part q (fun i => ¬s i) z g := by
  induction n with
  | zero => simp [consume,part]
  | succ n ih =>
    rw [consume,part,part]
    have E (a : Q) := ih (tail z) (tail s) _ _ (local_tail hf a) (local_tail hg a)
    by_cases h : s 0
    · rw [if_pos h,if_neg (not_not.mpr h)]
      simp only [cross,sum_mul]
      apply sum_congr rfl
      intro a _
      have F := local_off hg (not_not.mpr h) a q
      rw [E a,F,mul_assoc]
      rfl
    · rw [if_neg h,if_pos h]
      simp only [cross,mul_sum]
      apply sum_congr rfl
      intro a _
      rw [E a,local_off hf h a q,mul_left_comm]
      rfl

end Candidate.Mask
