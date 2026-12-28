import DepthMasks
import FragQuery

/-! A finite positive measure, viewed as its integration operator.
Used for composing the subprobability kernels of the restoration. -/
noncomputable section
namespace Comparison.Depth
open Finset Frag
open scoped Classical

structure Sample (X : Type) [Fintype X] where
  run : (X → ℝ) → ℝ
  rep : ∃ w : X → ℝ, (∀ x, 0 ≤ w x) ∧ ∀ f, run f = ∑ x, w x * f x

namespace Sample
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
instance : CoeFun (Sample X) (fun _ => (X → ℝ) → ℝ) := ⟨run⟩

def wt (s : Sample X) := s.rep.choose

theorem nn (s : Sample X) (x : X) : 0 ≤ s.wt x := s.rep.choose_spec.1 x

theorem sum (s : Sample X) (f : X → ℝ) : s f = ∑ x, s.wt x * f x := s.rep.choose_spec.2 f

def ofFn (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) : Sample X :=
  ⟨fun f => ∑ x, w x * f x,w,hw,fun _ => rfl⟩

def law (P : Law X) : Sample X := ofFn P.wt P.nn

def pure (x : X) : Sample X :=
  ⟨fun f => f x,fun z => if z = x then 1 else 0,
    fun z => by dsimp; split <;> simp,fun _ => by simp [ite_mul]⟩

def discard : Sample X := ⟨fun _ => 0,fun _ => 0,fun _ => le_rfl,fun _ => by simp⟩

def bind (s : Sample X) (k : X → Sample Y) : Sample Y := by
  refine ⟨fun f => s (fun x => k x f),fun y => ∑ x, s.wt x * (k x).wt y,
    fun y => sum_nonneg fun x _ => mul_nonneg (s.nn _) ((k x).nn _),?_⟩
  intro f
  dsimp only
  rw [s.sum]
  simp_rw [fun x => (k x).sum f]
  simp only [mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

def mass (s : Sample X) := s (fun _ => 1)
def prob (s : Sample X) (P : X → Prop) := s (ind P)

theorem prob_eq (s : Sample X) (P : X → Prop) : s.prob P = Frag.mass s.wt P :=
  (s.sum _).trans (mass_ind _ _).symm

theorem total (s : Sample X) : s.mass = ∑ x, s.wt x := by rw [mass,s.sum]; simp

theorem wt_at (s : Sample X) (x : X) : s.wt x = s.prob (· = x) := by
  rw [prob_eq]
  simp [Frag.mass]

theorem law_wt (P : Law X) (x : X) : (law P).wt x = P.wt x := by
  rw [wt_at]
  change ∑ z, P.wt z * ind (· = x) z = P.wt x
  simp [ind]

theorem law_mass (P : Law X) : (law P).mass = 1 := by rw [total]; simp [law_wt,P.total]

theorem le (s : Sample X) {f g : X → ℝ}
    (h : ∀ x, 0 < s.wt x → f x ≤ g x) : s f ≤ s g := by
  rw [s.sum,s.sum]
  refine sum_le_sum fun x _ => ?_
  rcases (s.nn x).eq_or_lt with he|hx
  · simp [← he]
  exact mul_le_mul_of_nonneg_left (h _ hx) hx.le

theorem nonneg (s : Sample X) {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ s f := by
  rw [s.sum]
  exact sum_nonneg fun x _ => mul_nonneg (s.nn _) (h _)

theorem mul (s : Sample X) (a : ℝ) (f : X → ℝ) :
    s (fun x => a * f x) = a * s f := by
  rw [s.sum,s.sum,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem add (s : Sample X) (f g : X → ℝ) :
    s (fun x => f x + g x) = s f + s g := by
  rw [s.sum,s.sum,s.sum]
  simp [mul_add,sum_add_distrib]

theorem const (s : Sample X) (a : ℝ) : s (fun _ => a) = s.mass * a := by
  rw [s.sum,total,sum_mul]

theorem bind_at (s : Sample X) (k : X → Sample Y) (y : Y) :
    (s.bind k).wt y = s (fun x => (k x).wt y) := by
  simp_rw [wt_at]
  rfl

theorem bind_pos {s : Sample X} {k : X → Sample Y} {y : Y}
    (h : 0 < (s.bind k).wt y) : ∃ x, 0 < s.wt x ∧ 0 < (k x).wt y := by
  rw [bind_at,s.sum] at h
  by_contra! hh
  refine not_le.mpr h (sum_nonpos fun x _ => ?_)
  rcases (s.nn x).eq_or_lt with he|hx
  · simp [← he]
  exact mul_nonpos_of_nonneg_of_nonpos hx.le (hh x hx)

theorem pure_pos {x y : X} (h : 0 < (pure x).wt y) : x = y := by
  rw [wt_at] at h
  change 0 < ind (· = y) x at h
  by_contra hn
  simp [ind,hn] at h

theorem discard_zero (x : X) : (discard : Sample X).wt x = 0 := by rw [wt_at]; rfl

theorem prob_or (s : Sample X) (P Q : X → Prop) :
    s.prob (fun x => P x ∨ Q x) ≤ s.prob P + s.prob Q := by
  rw [prob_eq,prob_eq,prob_eq]
  exact mass_or s.nn _ _

def keep (s : Sample X) (P : X → Prop) : Sample X :=
  s.bind fun x => if P x then pure x else discard

theorem keep_pos {s : Sample X} {P : X → Prop} {x : X} (h : 0 < (s.keep P).wt x) :
    0 < s.wt x ∧ P x := by
  obtain ⟨y,hy,he⟩ := bind_pos h
  by_cases hp : P y
  · rw [if_pos hp] at he
    exact (pure_pos he) ▸ (show 0 < s.wt y ∧ P y from ⟨hy,hp⟩)
  · rw [if_neg hp,discard_zero] at he
    exact False.elim (lt_irrefl _ he)

theorem keep_mass (s : Sample X) (P : X → Prop) :
    (s.keep P).mass = s.mass - s.prob (fun x => ¬ P x) := by
  rw [prob_eq,mass_neg,s.total,sub_sub_cancel]
  rw [← prob_eq]
  unfold prob keep mass
  change s (fun x => (if P x then pure x else discard) (fun _ => 1)) = _
  congr 1
  funext x
  by_cases h : P x <;> simp [h,ind,pure,discard]

theorem keep_le (s : Sample X) (P : X → Prop) {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (s.keep P) f ≤ s f := by
  apply s.le
  intro x _
  dsimp only
  by_cases h : P x
  · rw [if_pos h]; exact le_rfl
  · rw [if_neg h]; exact hf _

def mask {V : Type} [Fintype V] (p : ℝ) (h : 0 ≤ p) (h' : p ≤ 1) : Sample (Finset V) :=
  ofFn (ber p) (ber_nn h h')

end Sample
end Comparison.Depth
