import FlatProbe
import Agreement

noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {B C Ω I V : Type} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
  [Fintype Ω] [Fintype I]

def sectionBy (c : B → C) (k : C) (x : I × B → ℂ) (i : I) (b : B) : ℂ :=
  if c b = k then x (i,b) else 0

def pool (P : FlatProbe B Ω) (c : B → C) (x : I × B → ℂ)
    (k : C) (ω : Ω) (i : I) := P.run (sectionBy c k x i) ω

theorem pool_energy (P : FlatProbe B Ω) (c : B → C) (x : I × B → ℂ) :
    ∑ k, ∑ ω, mass (pool P c x k ω) = mass x := by
  rw [mass_prod]
  simp only [pool,mass]
  conv_lhs =>
    enter [2,k]
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp_rw [P.energy]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sum_eq_single_of_mem (c b) (mem_univ _)]
  · simp [sectionBy]
  · intro j _ hj; simp [sectionBy, Ne.symm hj]

omit [Fintype C] in
theorem pool_label (P : FlatProbe B Ω) (c : B → C) (x : I × B → ℂ)
    (word : V → I) (lab : V → B) (U : Finset V) (k : C)
    (hk : ∀ i ∈ U, c (lab i) = k) {p : ℝ}
    (cap : ∀ ω, (∑ i ∈ U, ‖pool P c x k ω (word i)‖)^2 ≤ p * mass (pool P c x k ω)) :
    (∑ i ∈ U, ‖x (word i,lab i)‖)^2 ≤ p * ∑ ω, mass (pool P c x k ω) := by
  have E : ∑ i ∈ U, ‖x (word i,lab i)‖ ≤
      ∑ ω, P.env ω * ∑ i ∈ U, ‖pool P c x k ω (word i)‖ := by
    simp only [mul_sum]
    rw [sum_comm (s := univ)]
    apply sum_le_sum
    intro i hi
    have H := P.extract (sectionBy c k x (word i)) (lab i)
    rw [show sectionBy c k x (word i) (lab i) = x (word i,lab i) from if_pos (hk i hi)] at H
    exact H
  apply (pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) E 2).trans
  apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans
  rw [P.unit,one_mul,mul_sum]
  exact sum_le_sum fun ω _ => cap ω

end Candidate
