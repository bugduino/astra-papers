import Regroup
import BoxSigned
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {R A B : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Nonempty A] {r n : ℕ}


theorem grouped_array (size : Fintype.card R = 2*r) (hn : 0 < n) (hsize : Fintype.card R ≤ n)
    (v x : (R → A) × B → ℂ)
    {m p : ℝ} (hm : 0 ≤ m) (hp : 0 ≤ p) (hu : unique_aux r v)
    (hf : bounded_marginal r v m) (cap : StationaryCap r (auxTensor x n) (p^n)) :
    overlap v x ^ 2 ≤ m * p * mass x := by
  let T := univ.filter (fun i => v i ≠ 0)
  let u (i : ↥T) := i.val.1
  let lab (i : ↥T) := i.val.2
  have E : overlap v x = ∑ i : ↥T, ‖v i.val‖ * ‖x (u i, lab i)‖ := by
    change _ = ∑ i : ↥T, ‖v i.val‖ * ‖x i.val‖
    rw [sum_coe_sort T (fun i => ‖v i‖ * ‖x i‖),overlap]
    symm
    apply sum_subset (subset_univ _)
    intro i hi h
    have e : v i = 0 := Classical.byContradiction fun a => h (mem_filter.mpr ⟨hi,a⟩)
    simp [e]
  rw [E]
  apply grouped_rate size hn hsize u lab _ hm hp (fun i => ‖v i.val‖) _ x cap
  · intro i j h e
    obtain ⟨S,hs,eq⟩ := h
    have hi : v (u i,lab i) ≠ 0 := (mem_filter.mp i.property).2
    have hj : v (u j,lab j) ≠ 0 := (mem_filter.mp j.property).2
    rw [← e] at hj
    exact Subtype.ext (Prod.ext (hu S hs (lab i) _ _ hi hj eq) e)
  · have H : marginal r (fun i : (R → A) × B => i.1) (fun i => ‖v i‖) m := by
      intro i S hs
      simpa only [eq_comm] using hf S hs (readRows S i.1)
    exact H.restrict T

end Candidate
