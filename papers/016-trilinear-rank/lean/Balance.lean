import ThreeSlices
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators

/- A finite lottery. The sample space can depend on the input. -/
namespace ThreeSlices
noncomputable section
open Finset Module
open scoped Classical

structure Law (α : Type) where
  I : Type
  [fin : Fintype I]
  p : I → ℝ
  pos : ∀ i, 0 ≤ p i
  norm : ∑ i, p i = 1
  out : I → α

attribute [instance] Law.fin

namespace Law
variable {α β : Type}

def mean (d : Law α) (f : α → ℝ) : ℝ := ∑ i, d.p i * f (d.out i)

def point (x : α) : Law α where
  I := Unit
  p := fun _ => 1
  pos := fun _ => zero_le_one
  norm := by simp
  out := fun _ => x

@[simp] theorem mean_point (x : α) (f : α → ℝ) : (point x).mean f = f x := by
  simp [mean, point]

def coin (d e : Law α) : Law α where
  I := d.I ⊕ e.I
  p := Sum.elim (fun i => d.p i / 2) (fun i => e.p i / 2)
  pos := by
    rintro (i|i)
    · exact div_nonneg (d.pos i) (by norm_num)
    · exact div_nonneg (e.pos i) (by norm_num)
  norm := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, ← sum_div, d.norm, e.norm]
    norm_num
  out := Sum.elim d.out e.out

theorem mean_coin (d e : Law α) (f : α → ℝ) :
    (coin d e).mean f = (d.mean f + e.mean f) / 2 := by
  simp only [mean, coin, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, div_mul_eq_mul_div, ← sum_div, add_div]

theorem sub_mean (d : Law α) (f : α → ℝ) (x : ℝ) :
    d.mean (fun i => x - f i) = x - d.mean f := by
  simp only [mean, mul_sub, sum_sub_distrib, ← sum_mul, d.norm, one_mul]

def mix {J : Type} [Fintype J] (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hn : ∑ j, w j = 1)
    (d : J → Law α) (g : J → α → β) : Law β where
  I := Σ j, (d j).I
  p := fun ji => w ji.1 * (d ji.1).p ji.2
  pos := fun ji => mul_nonneg (hw _) ((d _).pos _)
  norm := by simp only [Fintype.sum_sigma, ← mul_sum, Law.norm, mul_one, hn]
  out := fun ji => g ji.1 ((d ji.1).out ji.2)

theorem mean_mix {J : Type} [Fintype J] (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hn : ∑ j, w j = 1) (d : J → Law α) (g : J → α → β) (f : β → ℝ) :
    (mix w hw hn d g).mean f = ∑ j, w j * (d j).mean (fun i => f (g j i)) := by
  simp only [mean, mix, Fintype.sum_sigma, mul_assoc, mul_sum]

end Law

variable {F V W U : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [AddCommGroup U] [Module F U]
  [FiniteDimensional F V] [FiniteDimensional F W] [Fintype U]

set_option maxHeartbeats 1500000 in
theorem split (T : U →ₗ[F] V →ₗ[F] W) (X : Submodule F V) (Z : Submodule F W) :
    ∃ d : Law (Submodule F V × Submodule F W),
      (∀ i u, (d.out i).1.map (T u) ≤ (d.out i).2) ∧
      (Fintype.card U:ℝ) * (finrank F X - d.mean (fun p => finrank F p.1)) ≤ energy T X Z ∧
      (Fintype.card U:ℝ) * (d.mean (fun p => finrank F p.2) - finrank F Z) ≤ energy T X Z := by
  by_cases he : ∀ u, X.map (T u) ≤ Z
  · refine ⟨Law.point (X,Z),fun _ => he,?_⟩
    simp only [Law.mean_point, sub_self, mul_zero, and_self]
    unfold energy
    positivity
  push_neg at he
  obtain ⟨a,ha⟩ := he
  have hh := pivot_sum T a X Z
  have hx := hit_add (T a) X Z
  have hz := hit_eq (T a) X Z
  have hg := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le_sup_left (fun h => ha (le_sup_right.trans h.ge)) :
    Z < Z ⊔ X.map (T a))
  have hr : (hit (T a) X Z : ℝ) + finrank F (X ⊓ Z.comap (T a) : Submodule F V) =
      finrank F X := by exact_mod_cast hx
  have hp : (finrank F (Z ⊔ X.map (T a) : Submodule F W) : ℝ) =
      finrank F Z + (hit (T a) X Z : ℝ) := by exact_mod_cast hz
  obtain ⟨d,hd,dx,dz⟩ := split T (X ⊓ Z.comap (T a)) Z
  obtain ⟨e,he,ex,ez⟩ := split T X (Z ⊔ X.map (T a))
  refine ⟨d.coin e, ?_, ?_, ?_⟩
  · rintro (i|i)
    · exact hd i
    · exact he i
  · rw [Law.mean_coin, ← hr]
    rw [← hr] at ex
    linarith only [hh,dx,ex]
  · rw [Law.mean_coin]
    rw [hp] at ez
    linarith only [hh,dz,ez]
termination_by finrank F X + (finrank F W - finrank F Z)
decreasing_by
  all_goals
    have := (Z ⊔ X.map (T a) : Submodule F W).finrank_le
    omega

variable [Fintype F] [Fintype V] [FiniteDimensional F U]

def tiltedRank (T : U →ₗ[F] V →ₗ[F] W) : ℝ :=
  (∑ u, vol (T u) * rk (T u)) / mass T

omit [FiniteDimensional F W] [FiniteDimensional F U] in
theorem tilted_le (T : U →ₗ[F] V →ₗ[F] W) : tiltedRank T ≤ arank T := by
  rw [tiltedRank, div_le_iff₀ (mass_pos T), mul_comm]
  exact averaged T

set_option maxHeartbeats 2000000 in
omit [Fintype F] in
theorem balanced (T : U →ₗ[F] V →ₗ[F] W) :
    ∃ D : Law (Submodule F U × Submodule F V × Submodule F W),
      (∀ i, let p := D.out i
            (∀ u ∈ p.1, p.2.1.map (T u) ≤ p.2.2) ∧
            Slices T (finrank F (U ⧸ p.1)) (finrank F (V ⧸ p.2.1)) (finrank F p.2.2)) ∧
      D.mean (fun p => (finrank F U:ℝ) - finrank F p.1) ≤ tiltedRank T.flip ∧
      D.mean (fun p => (finrank F V:ℝ) - finrank F p.2.1) ≤ tiltedRank T ∧
      D.mean (fun p => finrank F p.2.2) ≤ tiltedRank T := by
  let L := fun v => LinearMap.ker (T.flip v)
  have cond : ∀ v, ∃ d : Law (Submodule F V × Submodule F W),
      (∀ i, ∀ u ∈ L v, (d.out i).1.map (T u) ≤ (d.out i).2) ∧
      vol (T.flip v) * d.mean (fun p => (finrank F V:ℝ) - finrank F p.1) ≤ fiberSum T v ∧
      vol (T.flip v) * d.mean (fun p => finrank F p.2) ≤ fiberSum T v := by
    intro v
    let G := T.comp (L v).subtype
    obtain ⟨d,h,hx,hz⟩ := split G ⊤ ⊥
    have e : energy G ⊤ ⊥ = fiberSum T v := by
      unfold energy fiberSum
      simp_rw [hit_full]
      rfl
    rw [e,finrank_top] at hx
    rw [e,finrank_bot,Nat.cast_zero,sub_zero] at hz
    refine ⟨d,fun i u hu => h i ⟨u,hu⟩, ?_, ?_⟩
    · rw [vol_ker, Law.sub_mean]
      exact hx
    · rw [vol_ker]
      exact hz
  choose d hc hx hz using cond
  let w := fun v => vol (T.flip v) / mass T
  have hw : ∀ v, 0 ≤ w v := fun v => (div_pos (vol_pos _) (mass_pos _)).le
  have hn : ∑ v, w v = 1 := by
    unfold w
    rw [← sum_div]
    change mass T.flip / mass T = 1
    rw [mass_flip,div_self (mass_pos T).ne']
  let g := fun v (p : Submodule F V × Submodule F W) => (L v,p)
  refine ⟨Law.mix w hw hn d g,?_,?_,?_,?_⟩
  · rintro ⟨v,i⟩
    exact ⟨hc v i, decomposition T _ _ _ (hc v i)⟩
  · rw [Law.mean_mix, tiltedRank, mass_flip]
    simp only [g, Law.mean, ← sum_mul, Law.norm, one_mul, w, div_mul_eq_mul_div, ← sum_div]
    apply le_of_eq
    congr 1
    apply sum_congr rfl
    intro v _
    have hr : (rk (T.flip v):ℝ) + finrank F (L v) = finrank F U := by
      exact_mod_cast (T.flip v).finrank_range_add_finrank_ker
    rw [← hr,add_sub_cancel_right]
  · rw [Law.mean_mix, tiltedRank, ← double_count]
    simp only [w,g,div_mul_eq_mul_div, ← sum_div]
    exact div_le_div_of_nonneg_right (sum_le_sum (fun v _ => hx v)) (mass_pos T).le
  · rw [Law.mean_mix, tiltedRank, ← double_count]
    simp only [w,g,div_mul_eq_mul_div, ← sum_div]
    exact div_le_div_of_nonneg_right (sum_le_sum (fun v _ => hz v)) (mass_pos T).le

end
end ThreeSlices
