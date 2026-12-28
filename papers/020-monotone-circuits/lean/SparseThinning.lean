import SparseAlphabet

/-! Downward closure of the product-coupling bound. -/
noncomputable section
namespace Sparse
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
  {p q t err : ℝ} {μ : Law (Finset V)}

def thinPlan (t : ℝ) (m : Matrix V) (y z : Finset V) :=
  ∑ x, m y x * thin t x (fun u => if u = z then 1 else 0)

theorem thinPlan_test (t : ℝ) (m : Matrix V) (y : Finset V) (F : Finset V → ℝ) :
    (∑ z, thinPlan t m y z * F z) = ∑ x, m y x * thin t x F := by
  unfold thinPlan
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  unfold thin
  simp only [mul_assoc,← mul_sum,sum_mul]
  congr 1
  rw [sum_comm]
  simp [mul_ite,ite_mul]

theorem Coupling.thinning (c : Coupling μ q err) (hq : 0 < q) (hq1 : q < 1)
    (ht : 0 < t) (ht1 : t < 1) : Nonempty (Coupling μ (q*t) err) := by
  refine ⟨⟨thinPlan t c.m,?_,?_,?_,?_⟩⟩
  · intro y z
    exact sum_nonneg fun x _ => mul_nonneg (c.nn _ _) (sum_nonneg fun w _ =>
      mul_nonneg (ber_pos ht ht1 _).le (by dsimp only; split <;> norm_num))
  · intro y
    simpa only [thin_const,mul_one,c.row] using thinPlan_test t c.m y (fun _ => 1)
  · intro z
    unfold col thinPlan
    rw [sum_comm]
    simp only [← sum_mul]
    change (∑ x, col c.m x * thin t x (fun u => if u = z then 1 else 0)) = _
    simp_rw [c.product]
    rw [thin_prod hq hq1 ht ht1]
    simp [mul_ite]
  · apply le_trans _ c.error
    refine sum_le_sum fun y _ => ?_
    rw [thinPlan_test t c.m y (lost y)]
    refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (c.nn y x)
    refine le_trans (thin_mono ht ht1 x (G:=fun _ => lost y x) ?_) (thin_const _ _ _).le
    intro w hw
    unfold lost
    by_cases h : x ⊆ y
    · simp [h,hw.trans h]
    · rw [if_neg h]; split <;> norm_num

theorem Coupling.down (hc : Nonempty (Coupling μ q err)) (hq1 : q < 1)
    (hp : 0 < p) (h : p ≤ q) : Nonempty (Coupling μ p err) := by
  rcases h.eq_or_lt with he | hh
  · exact he.symm ▸ hc
  have hq := hp.trans hh
  obtain ⟨c⟩ := hc
  simpa only [mul_div_cancel₀ _ hq.ne'] using
    c.thinning hq hq1 (div_pos hp hq) ((div_lt_one hq).mpr hh)

end Sparse
