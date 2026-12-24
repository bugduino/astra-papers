import Chart
noncomputable section
namespace Candidate
open Finset
open scoped Classical ComplexConjugate

theorem Mask.Operator.reindex {X Y X' Y' : Type} [Fintype X] [Fintype Y]
    [Fintype X'] [Fintype Y'] {M : X → Y → ℂ} {B : ℝ} (h : Operator M B)
    (e : X' ≃ X) (v : Y' ≃ Y) :
    Operator (fun i j => M (e i) (v j)) B := by
  intro f g
  have E := h (f ∘ e.symm) (g ∘ v.symm)
  have Ef : mass (f ∘ e.symm) = mass f := e.symm.sum_comp (fun i => ‖f i‖^2)
  have Eg : mass (g ∘ v.symm) = mass g := v.symm.sum_comp (fun i => ‖g i‖^2)
  rw [Ef,Eg] at E
  have Eg' (i : X') : applyRow (fun i j => M (e i) (v j)) g i =
      applyRow M (g ∘ v.symm) (e i) := by
    unfold applyRow
    rw [← Equiv.sum_comp v (fun j => M (e i) j * (g ∘ v.symm) j)]
    simp
  unfold cross at E
  rw [← Equiv.sum_comp e (fun i => conj ((f ∘ e.symm) i) * applyRow M (g ∘ v.symm) i)] at E
  simp only [Function.comp_apply, Equiv.symm_apply_apply] at E
  simp only [cross,Eg']
  exact E

namespace HalfCode
variable {R Q X Y : Type} [Fintype R] [DecidableEq R] [Fintype Q] [DecidableEq Q] {r n : ℕ}
variable (C : HalfCode R Q r) {P K L : Finset R}
variable (a : P → Q) (e : X ≃ (K → Q)) (v : Y ≃ (L → Q)) (z : ↥C.words → ℂ)

def coded {k : ℕ} (J : Fin k ↪ R) : Mask.Block X Y Q k :=
  fun x y b => ∑ w : ↥C.words, if C.read P w = a ∧ C.read K w = e x ∧
    C.read L w = v y ∧ w.val ∘ J = b then z w else 0

variable (J : Fin (n+1) ↪ R)
theorem coded_left (h : J 0 ∉ K) :
    Mask.leftMove (C.coded a e v z J) =
      C.coded a (addPosition e h) v z (removeFirst J) := by
  funext x y b
  simp only [Mask.leftMove,coded,read,readFirst,readMore',and_assoc,and_left_comm,and_comm]

theorem coded_right (h : J 0 ∉ L) :
    Mask.rightMove (C.coded a e v z J) =
      C.coded a e (addPosition v h) z (removeFirst J) := by
  funext x y b
  simp only [Mask.rightMove,coded,read,readFirst,readMore',and_assoc,and_left_comm,and_comm]

theorem coded_fixed (h : J 0 ∉ P) (c : Q) :
    Mask.slice (C.coded a e v z J) c =
      C.coded (addPin a h c) e v z (removeFirst J) := by
  funext x y b
  simp only [Mask.slice,coded,read,readFirst,readMore,and_assoc,and_left_comm,and_comm]

omit [DecidableEq R] [Fintype Q] in
theorem coded_empty (J₀ : Fin 0 ↪ R) :
    (fun x y => C.coded a e v z J₀ x y default) =
      fun x y => C.sliceMatrix a K L (fun w => z w.val) (e x) (v y) := by
  funext x y
  let F := fun w : ↥C.words => if e x = C.read K w then
      if v y = C.read L w then z w else 0 else 0
  have E : ∑ w : C.Pinned P a, F w.val =
      ∑ w : ↥C.words, if C.read P w = a then F w else 0 := by
    rw [← sum_filter (fun w : ↥C.words => C.read P w = a) F]
    symm
    exact sum_subtype _ (fun w => by simp) F
  change _ = ∑ w : C.Pinned P a, F w.val
  rw [E]
  apply sum_congr rfl
  intro w _
  have j0 : w.val ∘ J₀ = default := Subsingleton.elim _ _
  simp [F, j0, ite_and,eq_comm]

end HalfCode
end Candidate
