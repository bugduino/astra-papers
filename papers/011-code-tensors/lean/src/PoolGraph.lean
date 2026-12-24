import Pool
import ColorCount
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {B C Ω I V H : Type} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
  [Fintype Ω] [Fintype I] [Fintype V] [DecidableEq V] [Fintype H] [Nonempty H]

theorem sum_squared {ι : Type} [Fintype ι] (f : ι → ℝ) :
    (∑ i, f i)^2 ≤ (Fintype.card ι : ℝ) * ∑ i, (f i)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) f

/-- Only the stationary label determines the bucket. The choice of
which entries to test in that bucket is unconstrained. -/
theorem pool_graph (P : FlatProbe B Ω) (x : I × B → ℂ)
    (word : V → I) (lab : V → B) (e : V → V → Prop) (sym : ∀ i j, e i j → e j i)
    (f : H → B → C)
    (avg : ∀ i, ∑ h, (neighbours (fun j k => e j k ∧ f h (lab j) = f h (lab k)) i).card
      ≤ Fintype.card H * 1)
    {p : ℝ}
    (cap : ∀ h k ω (T : Finset V), (∀ i ∈ T, ∀ j ∈ T, e i j → i=j) →
      (∑ i ∈ T, ‖pool P (f h) x k ω (word i)‖)^2 ≤ p * mass (pool P (f h) x k ω)) :
    (∑ i, ‖x (word i,lab i)‖)^2 ≤ 64 * (Fintype.card C : ℝ) * p * mass x := by
  let w i := ‖x (word i,lab i)‖
  let G (h : H) (i j : V) := e i j ∧ f h (lab i) = f h (lab j)
  obtain ⟨h,U,hU,hW⟩ := mean_pack G (fun h i j a => ⟨sym i j a.1,a.2.symm⟩)
    w (fun _ => norm_nonneg _) 1 avg
  norm_num at hW
  let T (k : C) := U.filter (fun i => f h (lab i) = k)
  have L (k : C) : (∑ i ∈ T k, w i)^2 ≤ p * ∑ ω, mass (pool P (f h) x k ω) := by
    apply pool_label P _ x word lab (T k) k (fun i hi => (mem_filter.mp hi).2)
    intro ω
    apply cap
    intro i hi j hj E
    obtain ⟨iu,ei⟩ := mem_filter.mp hi
    obtain ⟨ju,ej⟩ := mem_filter.mp hj
    exact hU i iu j ju ⟨E,ei.trans ej.symm⟩
  have E := sum_squared (fun k => ∑ i ∈ T k, w i)
  have F : ∑ k, ∑ i ∈ T k, w i = ∑ i ∈ U, w i :=
    sum_fiberwise U (fun i => f h (lab i)) w
  rw [F] at E
  have A := sum_le_sum (s := univ) (fun k _ => L k)
  rw [← mul_sum, pool_energy] at A
  have B' := E.trans (mul_le_mul_of_nonneg_left A (Nat.cast_nonneg _))
  apply (pow_le_pow_left₀ (sum_nonneg (fun _ _ => norm_nonneg _)) hW 2).trans
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left B' (sq_nonneg _)).trans
  exact le_of_eq (by ring)
end Candidate
