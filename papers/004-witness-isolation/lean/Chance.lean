import Mathlib.Data.Complex.Exponential
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Expectations for finite experiments. The exchange law allows a draw to
move through any real linear functional. All experiments below are built
from finite weighted sets by composition. -/
namespace Iso
open Finset
noncomputable section

structure D (A : Type) where
  E : (A → ℝ) → ℝ
  const : ∀ c, E (fun _ => c) = c
  add : ∀ f g, E (fun i => f i + g i) = E f + E g
  mul : ∀ (c : ℝ) f, E (fun i => c * f i) = c * E f
  mono : ∀ {f g}, (∀ i, f i ≤ g i) → E f ≤ E g
  strict : ∀ {f g}, (∀ i, f i < g i) → E f < E g
  exchange : ∀ {B : Type} (G : (B → ℝ) → ℝ),
    (∀ f g, G (fun i => f i + g i) = G f + G g) →
    (∀ (c : ℝ) f, G (fun i => c * f i) = c * G f) →
    ∀ f : A → B → ℝ, E (fun a => G (f a)) = G (fun b => E (fun a => f a b))

namespace D
variable {A B C : Type} (p : D A) (q : D B)

theorem swap (f : A → B → ℝ) :
    p.E (fun a => q.E (f a)) = q.E (fun b => p.E (fun a => f a b)) :=
  p.exchange q.E q.add q.mul f

def point (x : A) : D A where
  E f := f x
  const _ := rfl
  add _ _ := rfl
  mul _ _ := rfl
  mono h := h x
  strict h := h x
  exchange _ _ _ _ := rfl

def bind (k : A → D B) : D B where
  E f := p.E fun a => (k a).E f
  const c := by simp only [D.const]
  add f g := by simp only [D.add]
  mul c f := by simp only [D.mul]
  mono h := p.mono fun a => (k a).mono h
  strict h := p.strict fun a => (k a).strict h
  exchange G ha hm f := by
    simp_rw [fun a => (k a).exchange G ha hm f]
    exact p.exchange G ha hm _

def map (g : A → B) : D B := p.bind fun a => point (g a)
@[simp] theorem eval_point (x : A) (f : A → ℝ) : (point x).E f = f x := rfl
@[simp] theorem eval_bind (k : A → D B) (f : B → ℝ) :
    (p.bind k).E f = p.E (fun a => (k a).E f) := rfl
@[simp] theorem eval_map (g : A → B) (f : B → ℝ) :
    (p.map g).E f = p.E (fun a => f (g a)) := rfl

theorem congr {f g} (h : ∀ a, f a = g a) : p.E f = p.E g := congrArg p.E (funext h)

theorem sum (s : Finset B) (f : A → B → ℝ) :
    p.E (fun a => ∑ i ∈ s, f a i) = ∑ i ∈ s, p.E (fun a => f a i) :=
  p.exchange (fun g => ∑ i ∈ s, g i) (fun _ _ => sum_add_distrib)
    (fun c g => (mul_sum s g c).symm) f

theorem sub (f g : A → ℝ) :
    p.E (fun a => f a - g a) = p.E f - p.E g := by
  rw [show (fun a => f a - g a) = (fun a => f a + -1 * g a) by funext a; rw [neg_one_mul, sub_eq_add_neg], p.add, p.mul, neg_one_mul, sub_eq_add_neg]

theorem right (f : A → ℝ) (c : ℝ) : p.E (fun a => f a * c) = p.E f * c := by
  simp_rw [mul_comm _ c, p.mul]

theorem le {f c} (h : ∀ a, f a ≤ c) : p.E f ≤ c := (p.mono h).trans_eq (p.const c)
theorem ge {f c} (h : ∀ a, c ≤ f a) : c ≤ p.E f := (p.const c).symm.trans_le (p.mono h)
theorem pick (f : A → ℝ) : ∃ a, f a ≤ p.E f := by
  by_contra! h
  exact lt_irrefl _ ((p.const (p.E f)).symm.trans_lt (p.strict h))

theorem high (f : A → ℝ) : ∃ a, p.E f ≤ f a := by
  by_contra! h
  exact lt_irrefl _ ((p.strict h).trans_eq (p.const (p.E f)))

def weighted (s : Finset A) (w : A → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hs : ∑ i ∈ s, w i = 1) : D A where
  E f := ∑ i ∈ s, w i * f i
  const c := by rw [← sum_mul, hs, one_mul]
  add f g := by simp only [mul_add, sum_add_distrib]
  mul c f := by rw [mul_sum]; exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  mono h := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i) (hw i hi)
  strict h := by
    have hp : ∃ i ∈ s, 0 < w i := by
      by_contra! h
      exact (not_le_of_gt zero_lt_one) (hs ▸ sum_nonpos h : (1:ℝ) ≤ 0)
    obtain ⟨i, hi, hpos⟩ := hp
    exact sum_lt_sum (fun j hj => mul_le_mul_of_nonneg_left (h j).le (hw j hj))
      ⟨i, hi, mul_lt_mul_of_pos_left (h i) hpos⟩
  exchange G ha hm f := by
    classical
    clear hw hs
    induction s using Finset.induction_on with
    | empty =>
      have hz := hm 0 (fun _ => 0)
      simp at hz
      simp [hz]
    | @insert a s h ih => simp only [sum_insert h, ha, hm, ih]

def avg (A : Type) [Fintype A] [Nonempty A] : D A :=
  weighted univ (fun _ => (Fintype.card A : ℝ)⁻¹)
    (fun _ _ => by positivity) (by simp [Fintype.card_ne_zero])

theorem avg_eq [Fintype A] [Nonempty A] (f : A → ℝ) :
    (avg A).E f = (∑ a, f a) / Fintype.card A := by
  change (∑ a, (Fintype.card A : ℝ)⁻¹ * f a) = _
  rw [← mul_sum, div_eq_mul_inv, mul_comm]

theorem avg_perm [Fintype A] [Nonempty A] (e : A ≃ A) (f : A → ℝ) :
    (avg A).E (fun a => f (e a)) = (avg A).E f := by
  rw [avg_eq, avg_eq, Fintype.sum_equiv e _ f (fun _ => rfl)]

end D

def bit (P : Prop) : ℝ := by classical exact if P then 1 else 0
@[simp] theorem bit_one {P : Prop} (h : P) : bit P = 1 := by simp [bit,h]
@[simp] theorem bit_zero {P : Prop} (h : ¬ P) : bit P = 0 := by simp [bit,h]
theorem bit_bounds (P : Prop) : 0 ≤ bit P ∧ bit P ≤ 1 := by
  by_cases h : P <;> simp [h]
end
end Iso
