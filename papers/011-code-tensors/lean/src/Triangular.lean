import LeafSweep
noncomputable section
namespace Candidate.Row.Net
open Finset
open scoped Classical

variable {T X : Type} (r : T → ℕ) (u : (T → X) → T → X)

def Earlier := ∀ t x y, (∀ s, r s < r t → x s = y s) → u x t = u y t

theorem agree (h : Earlier r u) (n : ℕ) (x y : T → X) :
    ∀ t, r t < n → (u^[n] x) t = (u^[n] y) t := by
  induction n with
  | zero => intro t ht; exact (Nat.not_lt_zero _ ht).elim
  | succ n ih =>
    intro t ht
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact h t _ _ fun s hs => ih s (hs.trans_le (Nat.le_of_lt_succ ht))

theorem unique [Fintype T] [Nonempty X] (h : Earlier r u) :
    ∃! x, u x = x := by
  let n := univ.sup r + 1
  have E (x y) : (u^[n]) x = (u^[n]) y :=
    funext fun t => agree r u h n x y t (Nat.lt_succ_of_le (le_sup (mem_univ t)))
  let x := Classical.arbitrary (T → X)
  refine ⟨(u^[n]) x,?_,?_⟩
  · change u ((u^[n]) x) = (u^[n]) x
    rw [← Function.iterate_succ_apply' u n x,Function.iterate_succ_apply]
    exact E _ _
  · intro y hy
    exact (Function.iterate_fixed hy n).symm.trans (E _ _)

end Candidate.Row.Net
