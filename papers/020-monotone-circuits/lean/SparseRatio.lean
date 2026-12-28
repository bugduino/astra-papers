import SparseThin
/-! Change of density under observation. All expectation identities are
finite sums, so null conditioning events incur no exceptions. -/
noncomputable section
namespace Sparse
open Finset
variable {V : Type*} [Fintype V] {p t r : ℝ} {μ : Law (Finset V)}

structure Tilt (p : ℝ) (μ : Law (Finset V)) where
  hp : 0 < p
  hp1 : p < 1
  mat : Matrix V
  plan : Plan μ mat
  opt : Optimal (Frag.ber p) mat

theorem tilt_exists (μ : Law (Finset V)) (hp : 0 < p) (hp1 : p < 1) :
    Nonempty (Tilt p μ) := by
  classical
  obtain ⟨m,hm,ho⟩ := optimal_exists μ (ber_pos hp hp1)
  exact ⟨⟨hp,hp1,m,hm,ho⟩⟩

namespace Tilt
variable (A : Tilt p μ)

def f := density (Frag.ber p) A.mat

theorem f_nn (x) : 0 ≤ A.f x := density_nn A.plan (ber_pos A.hp A.hp1) x

theorem f_anti {x z} (hz : z ⊆ x) : A.f x ≤ A.f z :=
  density_anti A.plan (ber_pos A.hp A.hp1) A.opt hz

theorem f_col (x) : Frag.ber p x * A.f x = col A.mat x :=
  mul_div_cancel₀ _ (ber_pos A.hp A.hp1 _).ne'

def cost := kl (col A.mat) (Frag.ber p)

theorem cost_min {τ} (h : Plan μ τ) : A.cost ≤ kl (col τ) (Frag.ber p) :=
  optimal_kl A.plan h (ber_pos A.hp A.hp1) A.opt

variable [DecidableEq V]

def g (t : ℝ) (u : Finset V) :=
  ∑ w, Frag.ber (remain p t) w * A.f (w ∪ u)

def b (t : ℝ) (F : Finset V) := ratio (A.g t) F

theorem g_nn (ht : 0 < t) (ht1 : t < 1) (u) : 0 ≤ A.g t u := by
  obtain ⟨hr,hr'⟩ := remain_bounds A.hp A.hp1 ht ht1
  exact sum_nonneg fun w _ => mul_nonneg (ber_pos hr hr' w).le (A.f_nn _)

theorem g_anti (ht : 0 < t) (ht1 : t < 1) {u z} (hz : z ⊆ u) : A.g t u ≤ A.g t z := by
  obtain ⟨hr,hr'⟩ := remain_bounds A.hp A.hp1 ht ht1
  exact sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
    (A.f_anti (union_subset_union (Subset.refl _) hz)) (ber_pos hr hr' w).le

theorem b_nn (ht : 0 < t) (ht1 : t < 1) (F u) :
    0 ≤ A.b t F u := div_nonneg (A.g_nn ht ht1 _) (A.g_nn ht ht1 _)

theorem b_le (ht : 0 < t) (ht1 : t < 1) (F u) : A.b t F u ≤ 1 := by
  unfold b ratio
  rcases (A.g_nn ht ht1 u).eq_or_lt with he | hp
  · rw [← he,div_zero]; norm_num
  rw [div_le_iff₀ hp,one_mul]
  exact A.g_anti ht ht1 subset_union_left

theorem b_cancel (ht : 0 < t) (ht1 : t < 1) (F u) : A.g t u * A.b t F u = A.g t (u ∪ F) := by
  unfold b ratio
  rcases (A.g_nn ht ht1 u).eq_or_lt with he | hp
  · rw [← he,zero_mul]
    exact le_antisymm (A.g_nn ht ht1 _) ((A.g_anti ht ht1 subset_union_left).trans he.ge)
  exact mul_div_cancel₀ _ hp.ne'

theorem b_union (ht : 0 < t) (ht1 : t < 1) (F T u) :
    A.b t (T ∪ F) u ≤ A.b t F (u ∪ T) := by
  have he : A.b t (T ∪ F) u = A.b t F (u ∪ T) * A.b t T u := by
    change A.g t (u ∪ (T ∪ F)) / A.g t u = _ * (A.g t (u ∪ T) / A.g t u)
    rw [← mul_div_assoc,mul_comm _ (A.g t (u ∪ T)),A.b_cancel ht ht1,union_assoc]
  rw [he]
  exact mul_le_of_le_one_right (A.b_nn ht ht1 _ _) (A.b_le ht ht1 _ _)

theorem obs (ht : 0 < t) (ht1 : t < 1) (F : Finset V → ℝ) :
    (∑ x, col A.mat x * thin t x F) =
      ∑ u, Frag.ber (p*t) u * (A.g t u * F u) := by
  have h := posterior A.hp A.hp1 ht ht1 (fun x u => A.f x * F u)
  refine Eq.trans ?_ (h.trans ?_)
  · refine sum_congr rfl fun x _ => ?_
    rw [← A.f_col x]
    unfold thin
    simp only [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · simp only [g,← mul_assoc,sum_mul]

theorem transfer (ht : 0 < t) (ht1 : t < 1) (T : Finset V) (F : Finset V → ℝ) :
    (∑ x, col A.mat x * ratio A.f T x * thin t x F) =
      ∑ x, col A.mat x * thin t x (fun u => A.b t T u * F u) := by
  have h := posterior A.hp A.hp1 ht ht1 (fun x u => A.f (x ∪ T) * F u)
  rw [A.obs ht ht1]
  calc
    _ = ∑ x, Frag.ber p x * thin t x (fun u => A.f (x ∪ T) * F u) := by
      refine sum_congr rfl fun x _ => ?_
      rw [show col A.mat x * ratio A.f T x = Frag.ber p x * A.f (x ∪ T) from
        tilt_cancel A.plan (ber_pos A.hp A.hp1) A.opt _ _]
      unfold thin
      simp only [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [h]
      refine sum_congr rfl fun u _ => ?_
      rw [← mul_assoc (A.g t u), A.b_cancel ht ht1]
      simp only [g,union_assoc,← mul_assoc,sum_mul]

theorem force (ht : 0 < t) (ht1 : t < 1) (v : V) (F : Finset V → ℝ)
    (hF : ∀ s, F (s ∪ {v}) = F s) :
    (∑ x, col A.mat x * thin t x (fun s => if v ∈ s then F s else 0)) =
      (p*t) * ∑ x, col A.mat x * ratio A.f {v} x * thin t x F := by
  rw [A.transfer ht ht1,A.obs ht ht1,A.obs ht ht1]
  have hpt := mul_pos A.hp ht
  have h := Frag.plant hpt {v} (fun u => A.g t u * F u)
  simp_rw [hF] at h
  conv_rhs =>
    simp only [← mul_assoc (A.g t _),A.b_cancel ht ht1]
    rw [h]
  rw [mul_sum]
  refine sum_congr rfl fun u _ => ?_
  by_cases hv : v ∈ u
  · simp [hv,Frag.like]
    field_simp [A.hp.ne',ht.ne']
    ring
  · simp [hv,Frag.like]

end Tilt
end Sparse
