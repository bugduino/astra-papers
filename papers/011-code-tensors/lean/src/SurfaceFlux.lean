import Surface
noncomputable section
namespace Candidate.Row.Net
open Finset
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {m : ℕ}

def center (h : I → ℝ) (t : I → Fin m) := ∑ i, ((t i).val : ℝ) * h i

theorem center_edge (h : I → ℝ) (t : I → Fin m) (i : I) :
    center h (edge t i) = center h t + h i := by
  simp [center,edge_val,add_mul,sum_add_distrib,ite_mul,apply_ite Nat.cast]

def freeChecks (m : ℕ) (j : I) :=
  (univ : Finset (I → Fin (m+1))) \ univ.image (fun t : I → Fin m => edge t j)

theorem free_iff (j : I) (v : I → Fin (m+1)) :
    v ∈ freeChecks m j ↔ Boundary (edge (I:=I) (m:=m)) v j := by
  simp [freeChecks,Boundary]

def centerChange (m : ℕ) (h : I → ℝ) :=
  (∑ v : I → Fin (m+1), center h v) - ∑ t : I → Fin m, center h t

theorem flux_digit (m : ℕ) (h : I → ℝ) (j : I) :
    ∑ v ∈ freeChecks m j, center h v =
      centerChange m h - (m : ℝ)^Fintype.card I * h j := by
  unfold freeChecks
  rw [sum_sdiff_eq_sub (subset_univ _),sum_image (edge_inj j).injOn]
  simp [center_edge,sum_add_distrib,Fintype.card_fun,centerChange,sub_add_eq_sub_sub]

def flux (m : ℕ) (h : I → ℝ) (D : Finset I) :=
  ∑ j ∈ Dᶜ, ∑ v ∈ freeChecks m j, center h v

theorem flux_identity (m : ℕ) (h : I → ℝ) (D : Finset I) :
    flux m h D = (Dᶜ.card : ℝ) * centerChange m h -
      (m : ℝ)^Fintype.card I * ((∑ i, h i) - ∑ i ∈ D, h i) := by
  unfold flux
  simp_rw [flux_digit]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,
    ← sum_add_sum_compl D h,add_sub_cancel_left]

theorem flux_pair (m : ℕ) (h : I → ℝ) (D E : Finset I) (hc : D.card = E.card) :
    flux m h D + flux m (-h) E =
      (m : ℝ)^Fintype.card I * ((∑ i ∈ D, h i) + ∑ i ∈ E, (-h) i) := by
  have H (n : ℕ) (v : I → Fin n) : center (-h) v = -center h v := by
    simp [center,sum_neg_distrib]
  have C : centerChange m (-h) = -centerChange m h := by
    simp only [centerChange,H,sum_neg_distrib]; ring
  rw [flux_identity,flux_identity,C,card_compl,card_compl,hc]
  simp only [Pi.neg_apply,sum_neg_distrib]
  ring

end Candidate.Row.Net
