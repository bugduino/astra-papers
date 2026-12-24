import Survival
noncomputable section
namespace Candidate.Mask
open Finset
open scoped Classical ComplexConjugate
variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ}

variable (p : Law)
theorem pair_survival (x y : labels Q n) :
    ∑ ω : sample Q n, sampleProb p ω * ‖kernel p ω x‖^2 * (if live ω y then 1 else 0) =
      p.θ^(diffAt x y).card := by
  let f (i : Fin n) (w : Q → Fin 5) := prob p w * ‖draw p (w (x i))‖^2 * on (w (y i))
  have E := Fintype.prod_sum f
  simp only [f,live_one,prod_mul_distrib] at E
  simp only [sampleProb,kernel,norm_prod,← prod_pow,Complex.norm_conj,← live_prod]
  rw [← E,diffAt,← prod_const,prod_filter]
  exact prod_congr rfl fun i _ => by by_cases h : x i = y i <;> simp [h]

def negate : Equiv.Perm (Fin 5) :=
  (Equiv.swap 1 2).trans (Equiv.swap 3 4)

theorem neg_draw (a : Fin 5) : draw p (negate a) = -draw p a := by
  fin_cases a <;> simp [negate,Equiv.swap_apply_def,draw]

theorem neg_weight (a : Fin 5) : weight p (negate a) = weight p a := by
  fin_cases a <;> simp [negate,Equiv.swap_apply_def,weight]

def flipAt (i : Fin n) (a : Q) : Equiv.Perm (sample Q n) :=
  Equiv.piCongrRight fun j => Equiv.piCongrRight fun b =>
    if j=i ∧ b=a then negate else Equiv.refl _

omit [Fintype Q] in
theorem flip_live (i : Fin n) (a : Q) (ω : sample Q n) (x : labels Q n) :
    live (flipAt i a ω) x ↔ live ω x := by
  have E : negate 0 = 0 := by decide
  unfold live
  apply forall_congr'
  intro j
  change (if j=i ∧ x j=a then negate else Equiv.refl _) (ω j (x j)) ≠ 0 ↔ _
  split
  · rw [← E,ne_eq,Equiv.apply_eq_iff_eq, E]
  · rfl

theorem flip_prob (i : Fin n) (a : Q) (ω : sample Q n) :
    sampleProb p (flipAt i a ω) = sampleProb p ω := by
  apply prod_congr rfl
  intro j _
  apply prod_congr rfl
  intro b _
  change weight p ((if j=i ∧ b=a then negate else Equiv.refl _) (ω j b)) = _
  split
  · exact neg_weight _ _
  · rfl

omit [Fintype Q] in
theorem flip_kernel (i : Fin n) (a : Q) (ω : sample Q n) (x : labels Q n) :
    kernel p (flipAt i a ω) x = if x i = a then - kernel p ω x else kernel p ω x := by
  unfold kernel
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j => conj (draw p (ω j (x j)))) (mem_univ i)]
  have E : ∏ j ∈ univ.erase i, conj (draw p (flipAt i a ω j (x j))) =
      ∏ j ∈ univ.erase i, conj (draw p (ω j (x j))) := by
    apply prod_congr rfl
    intro j hj
    simp [flipAt,(mem_erase.mp hj).1]
  rw [E]
  by_cases e : x i = a <;> simp [flipAt,e,neg_draw]
end Candidate.Mask
