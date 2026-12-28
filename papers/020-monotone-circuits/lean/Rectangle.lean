import Dag
import FragEvent

/-! Half-mass rectangles for either child of a triangle cover. No uniformity
or positivity of the individual atoms is needed. -/
noncomputable section
namespace Comparison
open Finset Frag
open scoped Classical
variable {X Y A J : Type} [Fintype X] [Fintype Y]

structure Law (X : Type) [Fintype X] where
  wt : X → ℝ
  nn : ∀ x, 0 ≤ wt x
  total : ∑ x, wt x = 1

namespace Law
variable (P : Law X)

theorem some_atom : ∃ x, 0 < P.wt x := pos_sum (P.total.symm ▸ (show (0:ℝ) < 1 by norm_num))

theorem all : mass P.wt (fun _ => True) = 1 := by simp [mass,P.total]

/-- The first value at which the lower cumulative distribution crosses 1/2.
Strict inequalities in one complementary pair handle repeated scores. -/
theorem median_exists (f : X → ℝ) :
    ∃ b, 1/2 ≤ mass P.wt (fun x => f x ≤ b) ∧ 1/2 ≤ mass P.wt (fun x => b ≤ f x) := by
  obtain ⟨x,hx⟩ := P.some_atom
  let T := univ.filter (fun y : X => 1/2 ≤ mass P.wt (fun i => f i ≤ f y))
  have ht : T.Nonempty := by
    obtain ⟨m,_,hm⟩ := exists_max_image univ f ⟨x,mem_univ _⟩
    refine ⟨m,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    have hu (j : X) := hm j (mem_univ _)
    simp [mass,hu,P.total]
    norm_num
  obtain ⟨a,ha,ha'⟩ := T.exists_min_image f ht
  refine ⟨f a,(mem_filter.mp ha).2,?_⟩
  let U := univ.filter fun i => f i < f a
  have hh : mass P.wt (fun i => f i < f a) ≤ 1/2 := by
    by_cases h : U.Nonempty
    · obtain ⟨v,hv,hv'⟩ := U.exists_max_image f h
      by_contra! hbad
      have hh := mass_subset (P := fun i => f i < f a) (Q := fun i => f i ≤ f v)
        P.nn (fun i _ hi => hv' i (mem_filter.mpr ⟨mem_univ _,hi⟩))
      exact not_lt.mpr (ha' v (mem_filter.mpr ⟨mem_univ _,hbad.le.trans hh⟩))
        (mem_filter.mp hv).2
    · have he (i) : ¬ f i < f a := fun hi => h ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
      simp [mass,he]
  have hh' := mass_neg P.wt (fun i => f i < f a)
  simp only [not_lt,P.total] at hh'
  linarith

end Law

def Inside (P : Law X) (U : X → Prop) := ∀ x, 0 < P.wt x → U x

def Box (P : Law X) (Q : Law Y) (f : X → ℝ) (g : Y → ℝ) :=
  ∀ x y, 0 < P.wt x → 0 < Q.wt y → f x ≤ g y

def Half (P : Law X) (Q : Law Y) (f : X → ℝ) (g : Y → ℝ) :=
  ∃ (U : X → Prop) (V : Y → Prop), 1/2 ≤ mass P.wt U ∧ 1/2 ≤ mass Q.wt V ∧
    ∀ x y, 0 < P.wt x → 0 < Q.wt y → U x → V y → f x ≤ g y

theorem half_cover {P : Law X} {Q : Law Y} {f f₁ f₂ : X → ℝ} {g g₁ g₂ : Y → ℝ}
    (h : Box P Q f g)
    (cover : ∀ x y, f x ≤ g y → f₁ x ≤ g₁ y ∨ f₂ x ≤ g₂ y) :
    Half P Q f₁ g₁ ∨ Half P Q f₂ g₂ := by
  obtain ⟨b,hb,hb'⟩ := P.median_exists f₁
  by_cases hc : 1/2 ≤ mass Q.wt (fun y => b ≤ g₁ y)
  · exact Or.inl ⟨_,_,hb,hc,fun _ _ _ _ hu hv => le_trans hu hv⟩
  · have hh := mass_neg Q.wt (fun y => b ≤ g₁ y)
    simp only [not_le,Q.total] at hh
    refine Or.inr ⟨_,fun y => g₁ y < b,hb',by linarith,?_⟩
    intro x y hx hy hu hv
    exact (cover x y (h x y hx hy)).resolve_left (not_le.mpr (hv.trans_le hu))

end Comparison
