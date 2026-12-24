import FiberSquare
noncomputable section
namespace Candidate.HalfCode
open Finset
open scoped Classical
variable {R A : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A] {r : ℕ}
  (C : HalfCode R A r) {I S U V : Finset R}

variable {u : R → A → ℝ} {t : ℕ}

theorem wt_limit (p : probRow u I) (h : I.card+t=r) (d : Disjoint S I)
    (hu : U ⊆ I) (c : U.card = min I.card (S.card-t)) (y : S → A) :
    C.wtRead u (I \ U) S y ≤ (Fintype.card A : ℝ)^(t-S.card) := by
  have H := card_sdiff hu
  by_cases b : r ≤ S.card
  · rw [card_eq_zero.mp (show (I \ U).card = 0 by omega),
        show t-S.card = 0 by omega,pow_zero]
    exact C.wt_large u b y
  · rw [C.wt_small u (d.mono_right sdiff_subset) (by omega),
        prod_eq_one (fun i hi => (p i (mem_sdiff.mp hi).1).2),one_mul,
        show r-S.card-(I \ U).card = t-S.card by omega]

theorem wt_second (p : probRow u I) (h : I.card+t=r) (hu : U ⊆ I) :
    (∑ w : ↥C.words, (∏ i ∈ U, u i (w.val i))^2 * ∏ i ∈ I \ U, u i (w.val i)) =
    (∏ i ∈ U, rowSq u i) * (Fintype.card A : ℝ)^t := by
  let v : R → A → ℝ := fun i a => if i ∈ U then (u i a)^2 else u i a
  have E := C.wt_total v (show I.card ≤ r by omega)
  rw [show r-I.card = t by omega] at E
  have H (w : ↥C.words) : (∏ i ∈ I, v i (w.val i)) =
      (∏ i ∈ U, u i (w.val i))^2 * ∏ i ∈ I \ U, u i (w.val i) := by
    rw [← prod_sdiff hu,mul_comm,← prod_pow]
    congr 1
    · exact prod_congr rfl fun i hi => by simp [v,hi]
    · exact prod_congr rfl fun i hi => by simp [v,(mem_sdiff.mp hi).2]
  simp_rw [H] at E
  rw [E,← prod_sdiff hu,prod_eq_one (s := I \ U) (fun i hi => by
    simp [v,(mem_sdiff.mp hi).2,(p i (mem_sdiff.mp hi).1).2]),one_mul]
  congr 1
  exact prod_congr rfl fun i hi => by simp [v,hi,rowSq]

theorem wt_sq (p : probRow u I) (h : I.card+t=r) (d : Disjoint S I)
    (hu : U ⊆ I) (c : U.card = min I.card (S.card-t)) :
    (∑ y, (C.wtRead u I S y)^2) ≤ (∏ i ∈ U, rowSq u i) *
      (Fintype.card A : ℝ)^t * (Fintype.card A : ℝ)^(t-S.card) := by
  let a := fun w : ↥C.words => ∏ i ∈ U, u i (w.val i)
  let b := fun w : ↥C.words => ∏ i ∈ I \ U, u i (w.val i)
  have B (w) : 0 ≤ b w := prod_nonneg fun i hi =>
    (p i (mem_sdiff.mp hi).1).1 _
  have E := fiber_square (C.read S) a b B (C.wt_limit p h d hu c)
  have H (w) : a w * b w = ∏ i ∈ I, u i (w.val i) := by
    unfold a b
    rw [mul_comm,prod_sdiff hu]
  simp_rw [H] at E
  rw [← C.wt_second p h hu]
  exact E

end Candidate.HalfCode
