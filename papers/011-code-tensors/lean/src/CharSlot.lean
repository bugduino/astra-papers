import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import LeafChamber
noncomputable section
namespace Candidate.Row.Dual
open Finset
open scoped Classical
variable {I A : Type} [DecidableEq I] [AddCommGroup A]

def slot (φ : AddChar (I → A) ℂ) (i : I) : AddChar A ℂ where
  toFun a := φ (Pi.single i a)
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by rw [Pi.single_add,AddChar.map_add_eq_mul]

theorem agree (φ ψ : AddChar (I → A) ℂ) [Fintype I] (x : I → A)
    (h : ∀ i, x i ≠ 0 → slot φ i = slot ψ i) : φ x = ψ x := by
  have E (V : Finset I) : φ (∑ i ∈ V, Pi.single i (x i)) = ψ (∑ i ∈ V, Pi.single i (x i)) := by
    induction V using Finset.induction_on with
    | empty => simp
    | @insert j V hj ih =>
      rw [sum_insert hj,AddChar.map_add_eq_mul,AddChar.map_add_eq_mul,ih]
      by_cases hj : x j = 0
      · simp [hj]
      change slot φ j (x j) * _ = slot ψ j (x j) * _
      rw [h j hj]
  simpa only [univ_sum_single] using E univ

def checks (H : AddSubgroup (I → A)) :=
  {φ : AddChar (I → A) ℂ // ∀ x : H, φ x.val = 1}

variable (H : AddSubgroup (I → A)) (D : Finset I)

def chart (h : Function.Bijective (fun x : H => readRows D x.val)) : H ≃+ (D → A) :=
  AddEquiv.ofBijective
    (show H →+ (D → A) from ⟨⟨fun x => readRows D x.val,rfl⟩,fun _ _ => rfl⟩) h

def residual (h : Function.Bijective (fun x : H => readRows D x.val)) (x : I → A) :=
  x - ((chart H D h).symm (readRows D x)).val

omit [DecidableEq I] in
theorem residual_add (h : Function.Bijective (fun x : H => readRows D x.val))
    (x y : I → A) : residual H D h (x+y) = residual H D h x + residual H D h y := by
  rw [residual,show readRows D (x+y) = readRows D x + readRows D y from rfl,map_add]
  change x+y-(_ + _) = (_-_) + (_-_)
  abel

omit [DecidableEq I] in
theorem vanishes (h : Function.Bijective (fun x : H => readRows D x.val)) (x : H) :
    residual H D h x.val = 0 := by
  change x.val - ((chart H D h).symm (chart H D h x)).val = 0
  rw [AddEquiv.symm_apply_apply,sub_self]

theorem fixed (h : Function.Bijective (fun x : H => readRows D x.val)) (i : I)
    (hi : i ∉ D) (a : A) : residual H D h (Pi.single i a) = Pi.single i a := by
  have E : readRows D (Pi.single i a) = 0 := by
    funext j
    have ne : j.val ≠ i := fun e => hi (e ▸ j.property)
    simp [readRows,Pi.single_apply,ne]
  rw [residual,E,map_zero]
  exact sub_zero _
end Candidate.Row.Dual
