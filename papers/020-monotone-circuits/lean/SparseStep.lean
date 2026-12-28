import SparseSelect

/-! The finite reduction from coupling to the expected number of
selected vertices. No asymptotic or probability estimates are assumed. -/
noncomputable section
namespace Sparse
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {p θ l σ τ : ℝ} {μ : Law (Finset V)}

namespace Tilt
variable (A : Tilt p μ)

theorem one_flag (h : Rates θ l σ τ) (B : Finset V) (v : V) (hv : v ∉ B) :
    badProb (A.sample h.hl h.llt) mask (σ/8 * (p*l)) B v ≤
      2 * A.avg (1/2) (fun K => A.residual θ l σ τ K v) := by
  let D := flag (A.sample h.hl h.llt) mask (σ/8 * (p*l)) B v
  have hd (s) : 0 ≤ D s ∧ D s ≤ 1 := by unfold D flag; split <;> norm_num
  have hD : badProb (A.sample h.hl h.llt) mask (σ/8 * (p*l)) B v = A.avg l D :=
    A.sample_mask h.hl h.llt D
  have he : 1/2*(2*l) = l := by ring
  have he' : 1/2*(2*θ) = θ := by ring
  let G (u : Finset V) := A.b θ {v} u * thin (l/θ) u D
  have ha :
      A.avg (1/2) (fun K => thin (2*l) K D) ≤
      8 * A.avg (1/2) (fun K => A.b (1/2) {v} K * thin (2*l) K D) +
      σ⁻¹ * A.avg (1/2) (fun K => thin (2*θ) K G) +
      A.avg (1/2) (fun K => A.residual θ l σ τ K v) := by
    simp only [A.avg_eq half_pos half_lt,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro K _
    rcases (A.weight_nn half_pos half_lt K).eq_or_lt with hz | hp
    · simp only [← hz,zero_mul,mul_zero,add_zero,le_refl]
    have hh := mul_le_mul_of_nonneg_left (A.selected_or_cost h K v D hd hp) hp.le
    simp only [mul_add,mul_left_comm (A.weight (1/2) K) 8,
      mul_left_comm (A.weight (1/2) K) σ⁻¹] at hh
    exact hh
  rw [A.avg_comp half_pos half_lt h.l₂pos h.l₂lt,he,
      A.avg_comp half_pos half_lt h.θ₂pos h.θ₂lt,he'] at ha
  have hhalf := A.flag_transfer (a:=σ/8) half_pos half_lt h.l₂pos h.l₂lt h.hl h.llt he B v hv
  have hu := A.flag_transfer (a:=σ/8) h.θpos h.θlt h.rpos h.rlt h.hl h.llt h.combine' B v hv
  have hbound : A.avg l D ≤
      8 * (σ/8 * A.avg l D) + σ⁻¹ * (σ/8 * A.avg l D) +
      A.avg (1/2) (fun K => A.residual θ l σ τ K v) :=
    ha.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hhalf (by norm_num))
      (mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr h.hσ.le))) le_rfl)
  have heq : σ⁻¹ * (σ/8 * A.avg l D) = A.avg l D / 8 := by field_simp [h.hσ.ne']
  have hn : 0 ≤ A.avg l D := by
    rw [A.avg_eq h.hl h.llt]
    exact sum_nonneg fun u _ => mul_nonneg (A.weight_nn h.hl h.llt u) (hd _).1
  rw [heq] at hbound
  rw [hD]
  linarith [mul_le_mul_of_nonneg_right h.hσ' hn]

theorem residual_sum (θ l σ τ : ℝ) (K : Finset V) :
    (∑ v, A.residual θ l σ τ K v) =
      (A.chosen θ l σ τ K).card + τ * (A.weak (1/2) K).card := by
  unfold residual
  rw [sum_add_distrib,← mul_sum]
  simp only [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]

def count (θ l σ τ : ℝ) :=
  A.avg (1/2) (fun K => (A.chosen θ l σ τ K).card)

theorem sum_flags (h : Rates θ l σ τ) (B : V → Finset V) (hB : ∀ v, v ∉ B v) :
    (∑ v, badProb (A.sample h.hl h.llt) mask (σ/8 * (p*l)) (B v) v) ≤
      2 * (A.count θ l σ τ + τ * (8*A.cost/p)) := by
  refine le_trans (sum_le_sum (s:=univ) (fun v _ => A.one_flag h (B v) v (hB v))) ?_
  rw [← mul_sum,← A.avg_sum half_pos half_lt (fun v K => A.residual θ l σ τ K v)]
  simp_rw [A.residual_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left A.half h.hτ.le))
  change _ ≤ A.count θ l σ τ + τ * A.avg (1/2) (fun K => (A.weak (1/2) K).card)
  unfold count
  rw [A.avg_eq half_pos half_lt,A.avg_eq half_pos half_lt,A.avg_eq half_pos half_lt,
    mul_sum,← sum_add_distrib]
  exact le_of_eq (sum_congr rfl fun _ _ => by ring)
end Tilt

theorem Coupling.weaken {q err err' : ℝ} (h : Nonempty (Coupling μ q err)) (he : err ≤ err') :
    Nonempty (Coupling μ q err') := h.map fun c =>
      ⟨c.m,c.nn,c.row,c.product,c.error.trans he⟩

/-- Single step for every choice of finite parameters, including the
product coupling on the original Y rather than merely the thinned word. -/
theorem one_step {V : Type*} [Fintype V] [LinearOrder V] {μ : Law (Finset V)}
    (A : Tilt p μ) (h : Rates θ l σ τ) {q : ℝ} (he : q = σ/8 * (p*l))
    (hq : 0 < q) (hq' : q ≤ 1/2) (B : Tilt q μ) :
    let E := 2 * (A.count θ l σ τ + τ * (8*A.cost/p))
    Nonempty (Coupling μ q (q*E)) ∧ B.cost / Real.log 2 ≤ 2*(q*E) := by
  intro E
  obtain ⟨c⟩ := cheap_law (A.sample h.hl h.llt) Tilt.mask Tilt.word
    (fun _ => inter_subset_right) hq hq'
  have hh : budget (A.sample h.hl h.llt) Tilt.mask q univ ≤ E := by
    rw [he]
    exact A.sum_flags h (fun v => univ.filter (· < v)) (by simp)
  have hr := c.result (A.sample_word h.hl h.llt) B
  exact ⟨Coupling.weaken hr.1 (mul_le_mul_of_nonneg_left hh hq.le),
    hr.2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh hq.le) (by norm_num))⟩

end Sparse
