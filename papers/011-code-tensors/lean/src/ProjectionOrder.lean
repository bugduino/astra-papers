import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
noncomputable section
namespace Candidate.ATG
open Finset
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] (v : Finset I → ℝ) (o : I ↪ ℕ)

def before (i : I) := univ.filter fun j => o j < o i

def inc (i : I) := v (insert i (before o i)) - v (before o i)

def Initial (S : Finset I) := ∀ i ∈ S, ∀ j, o j < o i → j ∈ S

def Descends (u : I → ℝ) := ∀ i j, o i < o j → u j ≤ u i

theorem telescope (h0 : v ∅ = 0) (S : Finset I) (h : Initial o S) :
    ∑ i ∈ S, inc v o i = v S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with hE|hE
    · simp [hE,h0]
    obtain ⟨i,hi,hm⟩ := S.exists_max_image o hE
    have B : before o i = S.erase i := by
      ext j
      rw [before,mem_filter,mem_erase]
      constructor
      · rintro ⟨_,hj⟩
        exact ⟨fun e => (ne_of_lt hj) (congrArg o e),h i hi j hj⟩
      · rintro ⟨hne,hj⟩
        exact ⟨mem_univ _,lt_of_le_of_ne (hm j hj) (fun e => hne (o.injective e))⟩
    have Hb : Initial o (before o i) := by
      intro j hj k hk
      exact mem_filter.mpr ⟨mem_univ _,hk.trans (mem_filter.mp hj).2⟩
    have A := ih (before o i) (B ▸ erase_ssubset hi) Hb
    rw [← add_sum_erase _ _ hi,← B,A,inc,sub_add_cancel,B,insert_erase hi]

theorem sum_all (h0 : v ∅ = 0) : ∑ i, inc v o i = v univ :=
  telescope v o h0 univ (fun _ _ _ _ => mem_univ _)

def high (u : I → ℝ) (t : ℝ) := univ.filter fun i => t < u i

theorem above (h0 : v ∅ = 0) (u : I → ℝ) (h : Descends o u) (t : ℝ) :
    ∑ i ∈ high u t, inc v o i = v (high u t) := by
  apply telescope v o h0
  intro i hi j hj
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.trans_le (h j i hj)⟩

theorem below (h0 : v ∅ = 0) (u : I → ℝ) (h : Descends o (-u)) (t : ℝ) :
    ∑ i ∈ (high u t)ᶜ, inc v o i = v (high u t)ᶜ := by
  apply telescope v o h0
  have E (i : I) : i ∈ (high u t)ᶜ ↔ u i ≤ t := by simp [high]
  intro i hi j hj
  exact (E j).mpr ((neg_le_neg_iff.mp (h j i hj)).trans ((E i).mp hi))
end Candidate.ATG
