import PermSpread
import FragRows
import FragProjection

/-! Independent product masks and the spread of subfamilies. -/
noncomputable section
namespace Comparison
open Finset Frag
open scoped Classical
variable {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E] [DecidableEq E]
  {p q R A : ℝ} {μ : X → ℝ} {row : X → Finset E}

def Law.pair (P : Law X) (Q : Law Y) : Law (X × Y) where
  wt a := P.wt a.1 * Q.wt a.2
  nn _ := mul_nonneg (P.nn _) (Q.nn _)
  total := by simp [Fintype.sum_prod_type,← mul_sum,Q.total,P.total]

def Law.cut (P : Law X) {S : X → Prop} (h : 0 < mass P.wt S) : Law X :=
  ⟨restrict P.wt S,restrict_nn P.nn S,restrict_sum h⟩

def Law.product (E : Type) [Fintype E] [DecidableEq E] (hq : 0 ≤ q) (hq' : q ≤ 1) :
    Law (Finset E) := ⟨ber q,ber_nn hq hq',ber_sum q E⟩

theorem Law.pair_mass (P : Law X) (Q : Law Y) (S : X × Y → Prop) :
    mass (P.pair Q).wt S = ∑ x, P.wt x * mass Q.wt (fun y => S (x,y)) := by
  unfold mass
  simp [Law.pair,Fintype.sum_prod_type,mul_sum,mul_ite]

theorem Law.rectangle (P : Law X) (Q : Law Y) (S : X → Prop) (T : Y → Prop) :
    mass (P.pair Q).wt (fun a => S a.1 ∧ T a.2) = mass P.wt S * mass Q.wt T := by
  rw [P.pair_mass]
  unfold mass
  rw [sum_mul]
  exact sum_congr rfl fun x _ => by by_cases hs : S x <;> simp [hs]

omit [Fintype E] in
theorem cap_mono (h : Cap R μ row) (hA : 0 < A) (ha : A ≤ R) : Cap A μ row := by
  refine cap_of_mass h.nn fun T => (cap_mass h _).trans ?_
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hA.le ha _)

theorem union_cap (P : Law X) (h : Cap R P.wt row)
    (hq : 0 < q) (hq' : q ≤ 1) :
    Cap ((R⁻¹ + q)⁻¹) (P.pair (Law.product E hq.le hq')).wt
      (fun a => row a.1 ∪ a.2) := by
  let Q := Law.product E hq.le hq'
  let H (U : Finset E) (T : Finset E) (a : X × Finset E) :=
    T ⊆ row a.1 ∧ U \ T ⊆ a.2
  refine cap_of_mass (P.pair Q).nn fun U => ?_
  have hcov (a : X × Finset E) (_ : 0 < (P.pair Q).wt a) (hu : U ⊆ row a.1 ∪ a.2) :
      ∃ T ∈ U.powerset, H U T a := by
    refine ⟨U ∩ row a.1,mem_powerset.mpr inter_subset_left,inter_subset_right,?_⟩
    intro e he
    obtain ⟨he,hne⟩ := mem_sdiff.mp he
    exact (mem_union.mp (hu he)).resolve_left fun h => hne (mem_inter.mpr ⟨he,h⟩)
  apply (mass_cover (P.pair Q).nn U.powerset (H U) hcov).trans
  rw [inv_pow,inv_inv,← Frag.binom]
  refine sum_le_sum fun T _ => ?_
  unfold H
  rw [Law.rectangle P Q (fun x => T ⊆ row x) (fun Z => U \ T ⊆ Z)]
  change mass P.wt _ * mass (ber q) (fun Z => U \ T ⊆ Z) ≤ _
  rw [ber_contains hq,inv_pow]
  exact mul_le_mul_of_nonneg_right (cap_mass h _) (by positivity)

theorem joint_cut (P : Law X) (hq : 0 < q) (hq' : q ≤ 1)
    (S : X × Finset E → Prop)
    (hs : ∀ x, 0 < P.wt x → fail q (fun U => S (x,U)) ≤ 1/10) :
    1/2 ≤ mass (P.pair (Law.product E hq.le hq')).wt S := by
  rw [Law.pair_mass]
  rw [show (1/2:ℝ) = ∑ x, P.wt x * (1/2) by rw [← sum_mul,P.total,one_mul]]
  refine sum_le_sum fun x _ => ?_
  rcases (P.nn x).eq_or_lt with he|hx
  · rw [← he,zero_mul,zero_mul]
  · have hh := hs x hx
    rw [fail_mass,mass_neg,ber_sum] at hh
    exact mul_le_mul_of_nonneg_left (show 1/2 ≤ mass (ber q) (fun U => S (x,U)) by linarith) hx.le

end Comparison
