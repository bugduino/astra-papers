import Chance
import Mathlib.Algebra.BigOperators.Fin

namespace Iso
open Finset Real
noncomputable section
namespace D
variable {A : Type} (p : D A)

def vec : (m : ℕ) → D (Fin m → A)
  | 0 => point Fin.elim0
  | m+1 => p.bind fun a => (vec m).map fun x => Fin.cons a x

theorem succ (m : ℕ) (f : (Fin (m+1) → A) → ℝ) :
    (p.vec (m+1)).E f = p.E fun a => (p.vec m).E fun x => f (Fin.cons a x) := rfl

theorem resample {m : ℕ} (i : Fin m) (f : (Fin m → A) → ℝ) :
    (p.vec m).E f = (p.vec m).E fun x => p.E fun a => f (Function.update x i a) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [succ, succ]
    cases i using Fin.cases with
    | zero =>
      have he (a b : A) (x : Fin m → A) :
          Function.update (Fin.cons a x : Fin (m+1) → A) 0 b = Fin.cons b x := by
        funext j
        cases j using Fin.cases <;> simp
      simp_rw [he, p.const]
      exact p.swap (p.vec m) (fun a x => f (Fin.cons a x))
    | succ i =>
      apply p.congr
      intro a
      rw [ih i]
      apply (p.vec m).congr
      intro x
      apply p.congr
      intro b
      congr 1
      funext j
      cases j using Fin.cases with
      | zero => rw [Function.update_of_ne (show (0:Fin (m+1)) ≠ i.succ from (Fin.succ_ne_zero i).symm), Fin.cons_zero, Fin.cons_zero]
      | succ j =>
        by_cases h : j = i
        · subst j; simp
        · simp [Function.update_of_ne h, Function.update_of_ne (show j.succ ≠ i.succ by simpa)]

theorem coordinate {m : ℕ} (i : Fin m) (f : A → ℝ) :
    (p.vec m).E (fun x => f (x i)) = p.E f := by
  rw [p.resample i]
  simp only [Function.update_self, const]

theorem factor {m : ℕ} (f : Fin m → A → ℝ) :
    (p.vec m).E (fun x => ∏ i, f i (x i)) = ∏ i, p.E (f i) := by
  induction m with
  | zero => simp [const]
  | succ m ih =>
    rw [succ, Fin.prod_univ_succ]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp_rw [D.mul, ih (fun i => f i.succ), D.right]

end D

theorem exp_quad {x : ℝ} (h : |x| ≤ 1) : exp x ≤ 1+x+x^2 := by
  have he := (abs_le.mp (Real.exp_bound h (n:=2) (by decide))).2
  norm_num [Finset.sum_range_succ, Nat.factorial, sq_abs] at he
  nlinarith [sq_nonneg x]

theorem exp_bits (b : ℕ) : (2:ℝ)^b ≤ exp b := by
  rw [← mul_one (b:ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _

variable {A : Type}

theorem moment (p : D A) (f : A → ℝ) {η μ : ℝ} (hp : 0 ≤ η) (hs : η ≤ 1)
    (hf : ∀ a, |f a| ≤ 1) (hm : p.E f ≤ μ) :
    p.E (fun a => exp (η * f a)) ≤ exp (η*μ + η^2) := by
  have h (a : A) : exp (η * f a) ≤ 1 + η * f a + η^2 := by
    have hu : |η * f a| ≤ η := by
      rw [abs_mul, abs_of_nonneg hp]
      exact mul_le_of_le_one_right hp (hf a)
    apply (exp_quad (hu.trans hs)).trans
    have hv := pow_le_pow_left₀ (abs_nonneg _) hu 2
    rw [sq_abs] at hv
    exact add_le_add_left hv _
  apply (p.mono h).trans
  rw [p.add, p.add, p.const, p.mul, p.const]
  linarith [mul_le_mul_of_nonneg_left hm hp, Real.add_one_le_exp (η*μ + η^2)]

theorem log_step (p : D A) (g : A → ℝ) (r : ℝ)
    (h : p.E (fun a => exp (g a)) ≤ exp r) : p.E g ≤ r := by
  have ha (a : A) : g a - r + 1 ≤ exp (g a) * (exp r)⁻¹ := by
    simpa [exp_sub,div_eq_mul_inv] using Real.add_one_le_exp (g a - r)
  have he := p.mono ha
  rw [p.add, p.sub, p.const, p.const, p.right] at he
  have hu := mul_le_mul_of_nonneg_right h (inv_nonneg.mpr (exp_pos r).le)
  rw [mul_inv_cancel₀ (exp_pos r).ne'] at hu
  linarith

/-- An observer may choose a score function after seeing the entire sample.
Only the number of distinct score functions is charged. -/
theorem observed {T : Type} [Fintype T] {m b : ℕ} (p : D A)
    (f : T → Fin m → A → ℝ) (choose : (Fin m → A) → T)
    (hb : Fintype.card T ≤ 2^b) {η μ : ℝ} (hp : 0 ≤ η) (hs : η ≤ 1)
    (hf : ∀ t i a, |f t i a| ≤ 1) (hm : ∀ t i, p.E (f t i) ≤ μ) :
    η * (p.vec m).E (fun x => ∑ i, f (choose x) i (x i)) ≤
      b + (m:ℝ) * (η*μ + η^2) := by
  rw [← D.mul]
  apply log_step
  let term (x : Fin m → A) (t : T) := exp (η * ∑ i, f t i (x i))
  have hi (x : Fin m → A) : term x (choose x) ≤ ∑ t, term x t :=
    single_le_sum (f:=term x) (fun t _ => (exp_pos _).le) (mem_univ _)
  apply ((p.vec m).mono hi).trans
  rw [D.sum]
  have hj (t : T) : (p.vec m).E (fun x => term x t) ≤ exp (m * (η*μ+η^2)) := by
    unfold term
    simp_rw [Finset.mul_sum, Real.exp_sum]
    rw [p.factor (fun i a => exp (η * f t i a)), Real.exp_nat_mul]
    have h := Finset.prod_le_prod (s:=univ)
      (fun i _ => p.ge (fun a => (exp_pos (η * f t i a)).le))
      (fun i _ => moment p (f t i) hp hs (hf t i) (hm t i))
    simpa using h
  apply (sum_le_sum (fun t _ => hj t)).trans
  rw [sum_const, nsmul_eq_mul, card_univ, exp_add]
  have hcard : (Fintype.card T:ℝ) ≤ (2:ℝ)^b := by exact_mod_cast hb
  exact mul_le_mul_of_nonneg_right (hcard.trans (exp_bits b)) (exp_pos _).le

end
end Iso
