import Codes
import Pins

/-! The balanced pin in 552. We leave floor(j/2) prescribed letters
and sum over the other omitted letters. -/
noncomputable section
namespace Candidate.HalfCode
open Finset
variable {R Q : Type} [Fintype R] [DecidableEq R] [Fintype Q] [DecidableEq Q]
variable {r : ℕ} (C : HalfCode R Q r)

/- On every set of r-|P| unpinned positions the pinned words have each
possible tuple exactly once. No hypotheses about the chosen tuple. -/
omit [DecidableEq Q] in
theorem pinned_bijective (P U : Finset R) (a : P → Q)
    (h : Disjoint P U) (hs : P.card + U.card = r) :
    Function.Bijective (fun w : {w : ↥C.words // C.read P w = a} => C.read U w.val) := by
  have H := C.two_blocks h hs
  constructor
  · intro x y he
    exact Subtype.ext (H.injective (Prod.ext (x.property.trans y.property.symm) he))
  · intro b
    obtain ⟨w,hw⟩ := H.surjective (a,b)
    exact ⟨⟨w,congrArg Prod.fst hw⟩,congrArg Prod.snd hw⟩

omit [DecidableEq Q] [Fintype Q] in
include C in
theorem balanced_even (I P : Finset R) (hp : P.card = I.card / 2)
    (he : Iᶜ.card % 2 = 0) : P.card + Iᶜ.card / 2 = r := by
  rw [card_compl,C.size] at he ⊢
  have hh : I.card ≤ 2*r := C.size ▸ card_le_univ I
  omega

omit [DecidableEq Q] [Fintype Q] in
include C in
theorem balanced_odd (I P : Finset R) (hp : P.card = I.card / 2)
    (he : Iᶜ.card % 2 = 1) : P.card + 1 + Iᶜ.card / 2 = r := by
  rw [card_compl,C.size] at he ⊢
  have hh : I.card ≤ 2*r := C.size ▸ card_le_univ I
  omega

/- The extra pin for the odd case is an arbitrary coordinate of the
remaining rows with an arbitrary letter. -/
omit [DecidableEq Q] in
theorem odd_slice (P U : Finset R) (a : P → Q) (i : R) (b : Q)
    (hi : i ∉ P) (hu : i ∉ U) (h : Disjoint P U) (hs : P.card + 1 + U.card = r) :
    Function.Bijective
      (fun w : {w : ↥C.words // C.read P w = a ∧ w.val i = b} => C.read U w.val) := by
  have dis : Disjoint (insert i P) U := by
    rw [disjoint_insert_left]
    exact ⟨hu,h⟩
  have H := C.two_blocks dis (by rw [card_insert_of_not_mem hi,hs])
  constructor
  · intro x y he
    apply Subtype.ext
    apply H.1
    refine Prod.ext ?_ he
    funext z
    rcases mem_insert.mp z.property with hz|hz
    · change x.val.val z.val = y.val.val z.val
      rw [hz,x.property.2,y.property.2]
    · exact congrFun (x.property.1.trans y.property.1.symm) ⟨z.val,hz⟩
  · intro y
    let a' : ↥(insert i P : Finset R) → Q := fun j =>
      if hj : j.val ∈ P then a ⟨j.val,hj⟩ else b
    obtain ⟨w,hw⟩ := H.2 (a',y)
    have h' : C.read (insert i P) w = a' := congrArg Prod.fst hw
    refine ⟨⟨w,?_,?_⟩,congrArg Prod.snd hw⟩
    · funext j
      have hh := congrFun h' ⟨j.val,mem_insert_of_mem j.property⟩
      simpa [read,readRows,a',j.property] using hh
    · have hh := congrFun h' ⟨i,mem_insert_self i P⟩
      simpa [a',read,readRows,hi] using hh

variable {I : Finset R}
open scoped Classical

omit [Fintype Q] in
theorem pinned_support (hi : I.card ≤ r) (P : Finset ↥I) (a : I → Q) (y : ↥Iᶜ → Q) :
    C.contract I (pin P a 0) y =
      if ∃ w : ↥C.words, C.read Iᶜ w = y ∧ ∀ i ∈ P, C.read I w i = a i then 1 else 0 := by
  classical
  have inj := C.determines (C.enough I hi)
  have he (w : ↥C.words) : pin P a 0 (C.read I w) =
      if ∀ i ∈ P, C.read I w i = a i then 1 else 0 := by
    split
    next h =>
      apply prod_eq_one
      intro i _
      by_cases hp : i ∈ P
      · simp [pinRow,hp,h i hp]
      · simp [pinRow,hp]
    next h =>
      push_neg at h
      obtain ⟨i,hp,hn⟩ := h
      exact prod_eq_zero (mem_univ i) (by simp [pinRow,hp,hn])
  split
  next h =>
    obtain ⟨w,rfl,hw⟩ := h
    simp only [contract,inj.eq_iff, Finset.sum_ite_eq', mem_univ, if_true, he, if_pos hw]
  next h =>
    unfold contract
    apply sum_eq_zero
    intro w _
    by_cases hw : C.read Iᶜ w = y
    · rw [if_pos hw,he,if_neg (fun ht => h ⟨w,hw,ht⟩)]
    · rw [if_neg hw]
end Candidate.HalfCode
end
