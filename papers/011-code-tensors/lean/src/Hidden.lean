import Leaf
noncomputable section
namespace Candidate.Row
open Finset
open scoped Classical
variable {A S T P Q : Type} [AddCommGroup A] [AddCommGroup S] [AddCommGroup T]
  [AddCommGroup P] [AddCommGroup Q]

namespace Scheme
variable [Fintype S] (F : Scheme A S P)

def multiplicity (c : ℝ) (a : A) (y : P) :=
  ∑ s, if F.see c a s = y then (1:ℕ) else 0

def kernelSize (c : ℝ) := F.multiplicity c 0 0

theorem kernel_pos (c : ℝ) : 0 < F.kernelSize c := by
  unfold kernelSize multiplicity
  exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨0,mem_univ _,by simp [F.see_zero]⟩

theorem same_size (c : ℝ) (a : A) (s : S) :
    F.multiplicity c a (F.see c a s) = F.kernelSize c := by
  unfold kernelSize multiplicity
  rw [← Equiv.sum_comp (Equiv.addRight s)]
  apply sum_congr rfl
  intro t _
  have E := F.see_add c 0 a t s
  rw [zero_add] at E
  simp [E]

theorem conditional_count (c : ℝ) (a b : A) (s : S) :
    F.multiplicity c b (F.see c a s) =
      if c ≤ F.height → b = a then F.kernelSize c else 0 := by
  split
  · rename_i h
    rcases le_or_gt c F.height with u|u
    · rw [h u,F.same_size]
    obtain ⟨t,ht⟩ := F.hidden c u (b-a)
    have E : F.see c b (t+s) = F.see c a s := by
      have K := F.see_add c (b-a) a t s
      rw [sub_add_cancel,show F.see c (b-a) t = 0 from ht,zero_add] at K
      exact K
    rw [← E,F.same_size]
  · rename_i h
    exact sum_eq_zero fun t _ => if_neg (fun e => h (fun u => F.recover u e))

end Scheme
end Candidate.Row
