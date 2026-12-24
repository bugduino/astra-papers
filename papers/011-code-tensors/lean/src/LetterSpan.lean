import LetterMatrix
noncomputable section
namespace Candidate.Letter
open Finset
open scoped ComplexConjugate Classical
variable {Q : Type} [Fintype Q] {D : Q × Q → ℂ} {u : Q → ℂ}

theorem extend_orth (hd : IsProj D) (hu : u ≠ 0)
    (perp : ∀ x, cross (act D x) u = 0) : IsProj (addOne D u) := by
  intro x y
  have E : cross u (act D y) = 0 := by rw [cross_adjoint,perp,map_zero]
  have neu : (mass u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (letter_positive hu).ne'
  rw [addOne_act,addOne_act,← sub_sub,cross_sum_left,letter_diff,hd,letter_scale,perp,
    mul_zero,sub_zero,zero_add,cross_smul,letter_diff,letter_diff,E,sub_zero,
    letter_scale,cross_self,div_mul_cancel₀ _ neu,sub_self,mul_zero]

theorem extend_mass (hd : IsProj D) (hu : u ≠ 0) (he : IsProj (addOne D u)) :
    mass (addOne D u) = mass D + 1 := by
  have neu : (mass u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (letter_positive hu).ne'
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, Complex.ofReal_one, trace_mass he, trace_mass hd]
  have H (j : Q) : addOne D u (j,j) =
      D (j,j) + conj (u j) * u j * (mass u : ℂ)⁻¹ := by unfold addOne; ring
  simp_rw [H]
  rw [sum_add_distrib,← sum_mul,← show cross u u = ∑ i, conj (u i) * u i from rfl,
    cross_self,mul_inv_cancel₀ neu]

theorem extend (hd : IsProj D) (v : Q → ℂ) :
    ∃ B, IsProj B ∧ act B v = v ∧ (∀ x, act D x = x → act B x = x) ∧ mass B ≤ mass D + 1 := by
  by_cases hv : act D v = v
  · exact ⟨D,hd,hv,fun _ e => e,by linarith⟩
  let a := v - act D v
  have ha : a ≠ 0 := sub_ne_zero.mpr (Ne.symm hv)
  have he := extend_orth hd ha (fun x => hd x v)
  have h (x) : cross a (act D x) = 0 := by rw [cross_adjoint,show cross (act D x) a = 0 from hd x v,map_zero]
  refine ⟨_,he,?_,?_,(extend_mass hd ha he).le⟩
  · have eq : cross a v = (mass a : ℂ) := by
      calc
        _ = cross a (v - act D v) := by rw [letter_diff,h,sub_zero]
        _ = _ := cross_self a
    rw [addOne_act,eq,div_self (Complex.ofReal_ne_zero.mpr (letter_positive ha).ne'),one_smul]
    exact add_sub_cancel _ _
  · intro x hx
    have hu : cross a x = 0 := by rw [← hx,h]
    rw [addOne_act,hx,hu,zero_div,zero_smul,add_zero]

/-- At most one new dimension is paid for each prescribed factor.
Linear dependence, zero factors, and the empty family are allowed. -/
theorem remove_vectors {ι : Type} (s : Finset ι) (V : ι → Q → ℂ) :
    ∃ D, IsProj D ∧ (∀ i ∈ s, act D (V i) = V i) ∧ mass D ≤ s.card := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0,fun _ _ => by simp [act,cross],by simp,by simp [mass]⟩
  | @insert i s hi ih =>
    obtain ⟨A,ha,fixed,b⟩ := ih
    obtain ⟨B,hb,fixi,preserve,cost⟩ := extend ha (V i)
    refine ⟨B,hb,?_,?_⟩
    · intro k hk
      rcases mem_insert.mp hk with rfl | hk
      · exact fixi
      · exact preserve _ (fixed _ hk)
    · rw [card_insert_of_not_mem hi,Nat.cast_add,Nat.cast_one]
      exact cost.trans (add_le_add_right b _)

end Candidate.Letter
