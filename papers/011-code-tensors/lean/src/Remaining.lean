import Branch

noncomputable section
namespace Candidate
open Finset
open scoped ComplexConjugate Classical
variable {R A Q : Type} [Fintype R] [DecidableEq R] [Fintype Q] [DecidableEq Q]
variable {I L : Finset R} {n r : ℕ}

structure Remaining (I L : Finset R) (J : Fin n ↪ R) (r : ℕ) : Prop where
  dis : Disjoint L I
  fresh : ∀ i, J i ∉ I ∧ J i ∉ L
  nonempty : 1 ≤ L.card
  size : L.card + I.card + n = 2*r
  room : n < r

variable {J : Fin (n+1) ↪ R}
omit [Fintype R] in
theorem Remaining.defer (s : Remaining I L J r) :
    Remaining I (insert (J 0) L) (removeFirst J) r := by
  obtain ⟨hi,hl⟩ := s.fresh 0
  refine ⟨disjoint_insert_left.mpr ⟨hi,s.dis⟩,?_,?_,?_,?_⟩
  · intro i
    obtain ⟨a,b⟩ := s.fresh i.succ
    exact ⟨a,fun e => (mem_insert.mp e).elim (fun he => Fin.succ_ne_zero i (J.injective he)) b⟩
  · rw [card_insert_of_not_mem hl]; omega
  · rw [card_insert_of_not_mem hl]; have := s.size; omega
  · have := s.room; omega

omit [Fintype R] [DecidableEq R] in
theorem Remaining.front (s : Remaining I L J r) :
    Chart I {J 0} L ∅ (removeFirst J) r := by
  obtain ⟨hi,hl⟩ := s.fresh 0
  refine ⟨by simp,by simp,by simp,by simpa using hi,s.dis,by simpa using hl,?_,
    by simp,s.nonempty,?_,?_⟩
  · intro i
    obtain ⟨a,b⟩ := s.fresh i.succ
    exact ⟨a,by simp,fun he => Fin.succ_ne_zero i (J.injective (mem_singleton.mp he)),b⟩
  · rw [card_empty,card_singleton]; have := s.size; omega
  · rw [card_empty]; have := s.room; omega

def oneRow (i : R) : Q ≃ (↥({i} : Finset R) → Q) where
  toFun a _ := a
  invFun f := f ⟨i,mem_singleton_self _⟩
  left_inv _ := rfl
  right_inv f := by
    funext j
    exact congrArg f (Subtype.ext (mem_singleton.mp j.property).symm)

omit [Fintype Q] [Fintype R] [DecidableEq R] [DecidableEq Q] in
theorem one_read (i : R) (x : R → Q) (a : Q) :
    readRows {i} x = oneRow i a ↔ x i = a := by
  rw [← Equiv.symm_apply_eq]
  rfl

namespace HalfCode
variable (C : HalfCode R Q r) (v : A ≃ (L → Q)) (z : ↥C.words → ℂ)

def target (J : Fin n ↪ R) : Mask.Input Q A n :=
  fun a b => ∑ w : ↥C.words, if C.read L w = v a ∧ w.val ∘ J = b then z w else 0

theorem defer_target (h : J 0 ∉ L) :
    Mask.deferRow (C.target v z J) =
      C.target ((Equiv.prodComm _ _).trans (addPosition v h)) z (removeFirst J) := by
  funext a b
  simp only [Mask.deferRow,target,read,readFirst,Equiv.trans_apply,readMore',
    Equiv.prodComm_apply,Prod.fst_swap,Prod.snd_swap,and_assoc,and_left_comm,and_comm]

omit [DecidableEq R] [Fintype Q] in
theorem front_target (q : ↥(∅ : Finset R) → Q) :
    (fun i a b => (C.target v z J) a (Mask.push i b)) =
      C.coded q (oneRow (J 0)) v z (removeFirst J) := by
  funext i a b
  have E (w : ↥C.words) : readRows ∅ w.val = q := Subsingleton.elim _ _
  simp only [coded,target,read,E,true_and,readFirst,one_read,and_assoc,and_left_comm,and_comm]

end HalfCode
end Candidate
