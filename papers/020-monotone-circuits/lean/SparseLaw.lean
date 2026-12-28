import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Finite probability laws written in expectation form. The law of any
finite-valued output is recovered by the actual point masses, see
`Law.expand`. Natural log units until conversion to bits. -/
noncomputable section
namespace Sparse
open Finset Real

structure Law (α : Type*) where
  E : (α → ℝ) → ℝ
  const : ∀ a, E (fun _ => a) = a
  add : ∀ f g, E (fun i => f i + g i) = E f + E g
  mul : ∀ (a : ℝ) f, E (fun i => a * f i) = a * E f
  mono : ∀ {f g}, (∀ i, f i ≤ g i) → E f ≤ E g

namespace Law
variable {α β γ : Type*}

def point (x : α) : Law α where
  E f := f x
  const _ := rfl
  add _ _ := rfl
  mul _ _ := rfl
  mono h := h x

def bind (P : Law α) (K : α → Law β) : Law β where
  E f := P.E fun i => (K i).E f
  const a := by simp only [const]
  add f g := by simp only [add]
  mul a f := by simp only [mul]
  mono h := P.mono fun i => (K i).mono h

def map (P : Law α) (f : α → β) := P.bind fun i => point (f i)

def mix (p : ℝ) (hp : 0 ≤ p) (h1 : p ≤ 1) (A B : Law α) : Law α where
  E f := (1-p)* A.E f + p * B.E f
  const a := by rw [A.const,B.const]; ring
  add f g := by rw [A.add,B.add]; ring
  mul a f := by rw [A.mul,B.mul]; ring
  mono h := add_le_add (mul_le_mul_of_nonneg_left (A.mono h) (sub_nonneg.mpr h1))
                         (mul_le_mul_of_nonneg_left (B.mono h) hp)

def ofMass [Fintype α] (m : α → ℝ) (hm : ∀ x, 0 ≤ m x)
    (h : ∑ x, m x = 1) : Law α where
  E f := ∑ x, m x * f x
  const a := by simp only [← sum_mul,h,one_mul]
  add f g := by simp only [mul_add, sum_add_distrib]
  mul a f := by rw [Finset.mul_sum]; exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  mono hfg := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hfg i) (hm i)

theorem sub (P : Law α) (f g : α → ℝ) :
    P.E (fun i => f i - g i) = P.E f - P.E g := by
  have hh := P.add (fun i => f i - g i) g
  simp only [sub_add_cancel] at hh
  exact eq_sub_of_add_eq hh.symm

theorem nn (P : Law α) {f : α → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ P.E f :=
  (P.const 0) ▸ P.mono (f := fun _ => 0) h

theorem sum (P : Law α) (s : Finset β) (f : β → α → ℝ) :
    P.E (fun i => ∑ j ∈ s, f j i) = ∑ j ∈ s, P.E (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,P.const]
  | @insert b s hb ih => simp only [sum_insert hb,P.add,ih]

theorem congr (P : Law α) {f g : α → ℝ} (h : ∀ i, f i = g i) : P.E f = P.E g :=
  congrArg _ (funext h)

def prob (P : Law α) (A : α → Prop) : ℝ := by
  classical
  exact P.E fun x => if A x then 1 else 0

def mass (P : Law α) (x : α) := P.prob (· = x)

theorem mass_nn (P : Law α) (x : α) : 0 ≤ P.mass x := by
  unfold mass prob
  apply P.nn
  intro i
  split <;> norm_num

theorem fiber (P : Law α) [Fintype β] [DecidableEq β] (t : α → β)
    (F : β → α → ℝ) :
    P.E (fun i => F (t i) i) = ∑ b, P.E (fun i => if t i = b then F b i else 0) := by
  rw [← P.sum]
  exact P.congr fun i => (Fintype.sum_ite_eq _ (fun b => F b i)).symm

theorem expand [Fintype α] (P : Law α) (f : α → ℝ) :
    P.E f = ∑ i, P.mass i * f i := by
  classical
  refine (P.fiber id (fun b _ => f b)).trans ?_
  refine sum_congr rfl fun b _ => ?_
  unfold mass prob
  rw [mul_comm, ← P.mul]
  exact P.congr fun i => by simp [mul_ite]

theorem mass_sum [Fintype α] (P : Law α) : ∑ i, P.mass i = 1 := by
  simpa only [one_mul,mul_one,P.const] using (P.expand (fun _ => 1)).symm

theorem map_mass [Fintype α] [DecidableEq β] (P : Law α) (f : α → β) (b : β) :
    (P.map f).mass b = ∑ i, if f i = b then P.mass i else 0 := by
  classical
  unfold mass prob map bind point
  rw [P.expand]
  simp [mul_ite,Law.mass,Law.prob]

theorem map_integral [Fintype β] (P : Law α) (f : α → β) (g : β → ℝ) :
    P.E (fun i => g (f i)) = ∑ i, (P.map f).mass i * g i :=
  (P.map f).expand g

end Law

/-- Relative entropy in nats. The reference law is positive on the support. -/
def kl {α : Type*} [Fintype α] (m b : α → ℝ) := ∑ i, m i * log (m i / b i)

/-- A bound on log-tests gives the actual relative entropy bound, including
when some output masses vanish. -/
theorem kl_test {α : Type*} [Fintype α] (P : Law α) (b : α → ℝ)
    (hb : ∀ i, 0 < b i) (hs : ∑ i, b i = 1) {C : ℝ}
    (h : ∀ F : α → ℝ, (∀ i, 0 < F i) →
      P.E (fun i => log (F i)) ≤ log (∑ i, b i * F i) + C) :
    kl P.mass b ≤ C := by
  by_contra! hlt
  let ε := (kl P.mass b - C)/2
  have he : 0 < ε := by unfold ε; linarith
  let F : α → ℝ := fun i => if P.mass i = 0 then ε else P.mass i / b i
  have hf (i) : 0 < F i := by
    unfold F
    split
    · exact he
    · rename_i hi
      exact div_pos (lt_of_le_of_ne (P.mass_nn i) (Ne.symm hi)) (hb i)
  have heq : P.E (fun i => log (F i)) = kl P.mass b := by
    rw [P.expand]
    exact sum_congr rfl fun i _ => by by_cases hi : P.mass i = 0 <;> simp [F,hi]
  have hs' : ∑ i, b i * F i ≤ 1 + ε := calc
    _ ≤ ∑ i, (P.mass i + ε * b i) := by
      refine sum_le_sum fun i _ => ?_
      unfold F
      split
      · rename_i hi; rw [hi,zero_add,mul_comm]
      · rw [mul_div_cancel₀ _ (hb i).ne']
        exact le_add_of_nonneg_right (mul_nonneg he.le (hb i).le)
    _ = _ := by rw [sum_add_distrib, P.mass_sum, ← mul_sum, hs, mul_one]
  have aux := (h F hf)
  rw [heq] at aux
  have hpos : 0 < ∑ i, b i * F i := by
    have hne : (univ : Finset α).Nonempty := by
      by_contra hh
      rw [not_nonempty_iff_eq_empty.mp hh,sum_empty] at hs
      norm_num at hs
    exact sum_pos (fun i _ => mul_pos (hb i) (hf i)) hne
  have hh := Real.log_le_sub_one_of_pos hpos
  unfold ε at *
  linarith

end Sparse
