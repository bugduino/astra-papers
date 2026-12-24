import RowFamily
import Exchange
noncomputable section
namespace Candidate.Row
open Finset
open scoped Classical
variable {R A : Type} [Fintype R] [DecidableEq R] [AddCommGroup A]
  {S P : R → Type} [∀ i, AddCommGroup (S i)] [∀ i, AddCommGroup (P i)]
  (F : ∀ i, Scheme A (S i) (P i))

variable {r : ℕ} (C : LinearHalf R A r)

omit [Fintype R] [DecidableEq R] in
theorem encode_zero : encode F 0 = 0 := by
  have E := encode_add F 0 0
  rw [zero_add] at E
  exact add_left_cancel ((add_zero _).trans E).symm

omit [Fintype R] [DecidableEq R] in
theorem encode_neg (x : (R → A) × (∀ i, S i)) :
    encode F (-x) = -encode F x := by
  rw [eq_neg_iff_add_eq_zero,← encode_add,neg_add_cancel,encode_zero]

/-- The encoded reference code, including independent random choices. -/
def reference : AddSubgroup (∀ i, P i) where
  carrier := {y | ∃ x : (R → A) × (∀ i, S i), x.1 ∈ C.words ∧ encode F x = y}
  zero_mem' := ⟨0,C.zero,encode_zero F⟩
  add_mem' := by
    rintro u v ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x+y,C.add hx hy,encode_add F x y⟩
  neg_mem' := by
    rintro u ⟨x,hx,rfl⟩
    exact ⟨-x,show -x.1 ∈ C.words by simpa using C.sub C.zero hx,encode_neg F x⟩

namespace Scheme
variable {B D E : Type} [AddCommGroup B] [AddCommGroup D] [AddCommGroup E]
variable (G : Scheme B D E)

def graph : AddSubgroup (B × E) where
  carrier := {y | ∃ s, G.send y.1 s = y.2}
  zero_mem' := by
    have H := G.add 0 0 0 0
    rw [zero_add,zero_add] at H
    exact ⟨0,add_left_cancel ((add_zero _).trans H).symm⟩
  add_mem' := by
    rintro u v ⟨s,hs⟩ ⟨t,ht⟩
    exact ⟨s+t,(G.add u.1 v.1 s t).trans (by rw [hs,ht];rfl)⟩
  neg_mem' := by
    rintro u ⟨s,hs⟩
    have H := G.add 0 0 0 0
    rw [zero_add,zero_add] at H
    have Z : G.send 0 0 = 0 := add_left_cancel ((add_zero _).trans H).symm
    refine ⟨-s,show G.send (-u.1) (-s) = -u.2 from ?_⟩
    rw [eq_neg_iff_add_eq_zero,← hs,← G.add,neg_add_cancel,neg_add_cancel,Z]
end Scheme
end Candidate.Row
