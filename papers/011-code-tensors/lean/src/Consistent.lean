import ReadNorm
noncomputable section
namespace Candidate.HalfCode
open Finset
open scoped Classical
variable {R A : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A] {r : ℕ}
  (C : HalfCode R A r) {I S U V : Finset R}

omit [DecidableEq R] in
theorem marg_positive {u : R → A → ℝ} (p : probRow u I) (S : Finset R) (y : S → A) :
    0 ≤ C.margProb u I S y := by
  apply div_nonneg _ (by positivity)
  apply sum_nonneg
  intro w _
  split
  · exact prod_nonneg fun i hi => (p i hi).1 _
  · exact le_rfl

theorem marg_of_all (u : R → A → ℝ) (d : Disjoint S I) (y : S → A) :
    C.margProb u I S y = ∑ z : ↥Iᶜ → A,
      if (fun i : S => z ⟨i.val, mem_compl.mpr (disjoint_left.mp d i.property)⟩) = y
      then C.margProb u I Iᶜ z else 0 := by
  let f : (↥Iᶜ → A) → (S → A) :=
    fun z i => z ⟨i.val, mem_compl.mpr (disjoint_left.mp d i.property)⟩
  let m := fun w : ↥C.words => ∏ i ∈ I, u i (w.val i)
  have E : C.wtRead u I S y = ∑ z : ↥Iᶜ → A,
      if f z = y then C.wtRead u I Iᶜ z else 0 := by
    have H (z : ↥Iᶜ → A) : (if f z = y then C.wtRead u I Iᶜ z else 0) =
        ∑ w : ↥C.words, if C.read Iᶜ w = z then (if C.read S w = y then m w else 0) else 0 := by
      rw [wtRead,← sum_filter]
      by_cases eq : f z = y
      · rw [if_pos eq,← sum_filter]
        apply sum_congr rfl
        intro w hw
        have h : C.read S w = y := (congrArg f (mem_filter.mp hw).2).trans eq
        rw [if_pos h]
      · rw [if_neg eq,← sum_filter]
        symm
        apply sum_eq_zero
        intro w hw
        exact if_neg (fun h => eq ((congrArg f (mem_filter.mp hw).2).symm.trans h))
    simp_rw [H]
    rw [sum_comm]
    simp [m,wtRead]
  simp only [margProb,E,div_eq_mul_inv,sum_mul,ite_mul,zero_mul]
  rfl
end Candidate.HalfCode
