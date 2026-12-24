import LeafChoice
noncomputable section
namespace Candidate.Row
open Finset
open scoped Classical
namespace Sweep
variable {X I A : Type} [Fintype I] (w : X → I → A)
  (o : I ↪ ℕ) (D : Finset I)

omit [Fintype I] in
theorem causal (h : Rule w o D) (x y : X) (i : I)
    (H : ∀ j ∈ D, o j ≤ o i → w x j = w y j) : w x i = w y i := by
  suffices ∀ n : ℕ, ∀ j, o j < n → o j ≤ o i → w x j = w y j from
    this (o i+1) i (Nat.lt_succ_self _) le_rfl
  intro n
  induction n with
  | zero => intro j h; exact (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    intro j hj hji
    by_cases hjD : j ∈ D
    · exact H j hjD hji
    apply (h j y).2 hjD
    intro k hk
    exact ih k (hk.trans_le (Nat.le_of_lt_succ hj)) (hk.le.trans hji)

omit [Fintype I] in
theorem extend (h : Rule w o D) [Nonempty X] (a : D → A) (n : ℕ) :
    ∃ x, ∀ i : D, o i.val < n → w x i.val = a i := by
  induction n with
  | zero => exact ⟨Classical.arbitrary X,fun i hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ n ih =>
    obtain ⟨x,hx⟩ := ih
    by_cases H : ∃ i : D, o i.val = n
    · obtain ⟨i,hi⟩ := H
      obtain ⟨y,hy,e⟩ := (h i.val x).1 i.property (a i)
      refine ⟨y,?_⟩
      intro j hj
      rcases (Nat.le_of_lt_succ hj).eq_or_lt with E|E
      · have : j = i := Subtype.ext (o.injective (E.trans hi.symm))
        subst j; exact e
      exact (hy j.val (E.trans_eq hi.symm)).trans (hx j E)
    · refine ⟨x,?_⟩
      intro i hi
      apply hx
      exact lt_of_le_of_ne (Nat.le_of_lt_succ hi) (fun e => H ⟨i,e⟩)

theorem project (h : Rule w o D) [Nonempty X] (hw : Function.Injective w) :
    Function.Bijective (fun x => readRows D (w x)) := by
  constructor
  · intro x y he
    apply hw
    funext i
    exact causal w o D h x y i (fun j hj _ => congrFun he ⟨j,hj⟩)
  · intro a
    obtain ⟨x,hx⟩ := extend w o D h a (univ.sup o + 1)
    exact ⟨x,funext fun i => hx i (Nat.lt_succ_of_le (le_sup (mem_univ i.val)))⟩
end Sweep
end Candidate.Row
