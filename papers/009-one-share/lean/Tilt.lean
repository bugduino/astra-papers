import Gaps
import Mathlib.Topology.Order.IntermediateValue

namespace Astra.Share
noncomputable section
open Classical Finset Real
variable {I : Type} [Fintype I] {F : Finset (V I)} {h : Fn I} {μ : ℝ}

/-- Reciprocal of the single largest term's share, even at a tie. -/
def mass (F : Finset (V I)) (h : Fn I) (x : V I) :=
  partition F (zoom x) / exp (h x)

def Rich (F : Finset (V I)) (h : Fn I) (μ : ℝ) (x : V I) :=
  μ ≤ ((F.filter (fun a => form a x = h x)).card : ℝ)

lemma mass_eq (hb : Binary F) (h : Fn I) (x : V I) :
    mass F h x = ∑ a ∈ F, exp (form a x - h x) := by
  rw [mass,partition,div_eq_mul_inv,sum_mul]
  exact sum_congr rfl fun a ha => by rw [weight_exp hb ha,exp_sub,div_eq_mul_inv]

lemma top_at (hs : Supports F h) (x : V I) {y} (hy : y ∈ F)
    (hu : ∀ a ∈ F, form a x ≤ form y x) : h x = form y x := by
  obtain ⟨le,z,hz,hz'⟩ := hs x
  exact le_antisymm (hz' ▸ hu z hz) (le y hy)

lemma top_scale (hs : Supports F h) (x : V I) {t : ℝ} (ht : 0 ≤ t) :
    h (t • x) = t*h x := by
  obtain ⟨hu,y,hy,he⟩ := hs x
  rw [top_at hs _ hy (by
    intro a ha
    rw [form_smul,form_smul]
    exact mul_le_mul_of_nonneg_left ((hu a ha).trans_eq he.symm) ht),form_smul,he]

lemma rich_ray (hb : Binary F) (hs : Supports F h) {x} (hr : Rich F h μ x)
    {t : ℝ} (ht : 0 ≤ t) : μ ≤ mass F h (t • x) := by
  rw [mass_eq hb]
  let S := F.filter fun a => form a x = h x
  have he : (∑ a ∈ S, exp (form a (t • x) - h (t • x))) = (S.card : ℝ) := by
    calc
      _ = ∑ _a ∈ S, (1:ℝ) := sum_congr rfl fun a ha => by
        rw [form_smul,top_scale hs x ht,(mem_filter.mp ha).2,sub_self,exp_zero]
      _ = _ := by simp
  exact le_trans (show μ ≤ (S.card : ℝ) from hr)
    (he.ge.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => (exp_pos _).le)))

def favor (y : V I) : V I := fun i => if y i = 1 then 1 else -1

lemma gain (hb : Binary F) {y a} (hy : y ∈ F) (ha : a ∈ F) (hne : a ≠ y) :
    1 ≤ form y (favor y) - form a (favor y) := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  rw [form,form,← sum_sub_distrib]
  apply le_trans _ (single_le_sum (f:=fun i => y i * favor y i - a i * favor y i)
    (fun i _ => ?_) (mem_univ j))
  · rcases hb y hy j with ey|ey <;> rcases hb a ha j with ea|ea <;>
      norm_num [favor,ey,ea] at hj ⊢
  · rcases hb y hy i with ey|ey <;> rcases hb a ha i with ea|ea <;> norm_num [favor,ey,ea]

lemma tilt_score (hb : Binary F) (hs : Supports F h) (x : V I) {y}
    (hy : y ∈ F) (he : form y x = h x) {u : ℝ} (hu : 0 ≤ u) :
    h (x + u • favor y) = h x + u*form y (favor y) := by
  rw [top_at hs _ hy,form_add,form_smul,he]
  intro a ha
  by_cases e : a = y
  · rw [e]
  rw [form_add,form_add,form_smul,form_smul,he]
  exact add_le_add ((hs x).1 a ha) (mul_le_mul_of_nonneg_left (by linarith [gain hb hy ha e]) hu)

omit [Fintype I] in
lemma outer (F : Finset (V I)) (hμ : 1 < μ) :
    ∃ U : ℝ, 0 ≤ U ∧ 1 + F.card * exp (-U) ≤ μ := by
  let r := min 1 ((μ-1)/(F.card+1:ℝ))
  have hr : 0 < r := lt_min zero_lt_one (div_pos (by linarith) (by positivity))
  refine ⟨-log r,neg_nonneg.mpr (log_nonpos hr.le (min_le_left _ _)),?_⟩
  rw [neg_neg,exp_log hr]
  have h := (le_div_iff₀ (by positivity : 0 < (F.card+1:ℝ))).mp
    (show r ≤ (μ-1)/(F.card+1:ℝ) from min_le_right _ _)
  linarith

/-- A displacement of uniformly bounded size takes the entire cap onto its boundary. -/
theorem tilt (hb : Binary F) (hs : Supports F h) (hμ : 1 < μ) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ x, μ ≤ mass F h x →
      ∃ z, Small z U ∧ mass F h (x+z) = μ := by
  obtain ⟨U,hu,hU⟩ := outer F hμ
  refine ⟨U,hu,fun x hx => ?_⟩
  obtain ⟨ub,y,hy,he⟩ := hs x
  let g (u : ℝ) := ∑ a ∈ F, exp (form a x + u * form a (favor y) -
    (h x + u * form y (favor y)))
  have eq (u : ℝ) (ht : 0 ≤ u) : g u = mass F h (x + u • favor y) := by
    rw [mass_eq hb,tilt_score hb hs x hy he ht]
    exact sum_congr rfl fun _ _ => by rw [form_add,form_smul]
  have h0 : μ ≤ g 0 := by rw [eq 0 le_rfl,zero_smul,add_zero]; exact hx
  have h1 : g U ≤ μ := by
    calc
      g U ≤ ∑ a ∈ F, ((if a = y then 1 else 0) + exp (-U)) := by
        apply sum_le_sum
        intro a ha
        by_cases e : a = y
        · subst a
          simp [he,(exp_pos _).le]
        rw [if_neg e,zero_add,exp_le_exp]
        linarith [mul_le_mul_of_nonneg_left (gain hb hy ha e) hu,ub a ha]
      _ = 1 + F.card * exp (-U) := by simp [sum_add_distrib,hy]
      _ ≤ μ := hU
  have con : Continuous g := by
    apply continuous_finset_sum
    intro i _
    exact Continuous.rexp (by fun_prop)
  obtain ⟨u,ht,hg⟩ := intermediate_value_Icc' hu con.continuousOn
    (show μ ∈ Set.Icc (g U) (g 0) from ⟨h1,h0⟩)
  refine ⟨u • favor y,?_,(eq u ht.1).symm.trans hg⟩
  intro i
  simp only [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg ht.1]
  unfold favor
  split <;> simpa using ht.2

end
end Astra.Share
