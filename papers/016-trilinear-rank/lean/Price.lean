import Admissible
import Rigidity

/-! The minimum cost over contractions is attained and is also the minimum
    over unrestricted slice decompositions. Scaling translates actual prices
    to exponents for the two-projection induction. -/
namespace ThreeSlices
noncomputable section
open Finset Module
open scoped Classical
variable {F V W U : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [AddCommGroup U] [Module F U]
variable {T : U →ₗ[F] V →ₗ[F] W} {X : Submodule F V} {Z : Submodule F W}
variable [FiniteDimensional F U] [FiniteDimensional F V] [FiniteDimensional F W]
  {a b c s : ℝ}

def Optimal (T : U →ₗ[F] V →ₗ[F] W) (a b c s : ℝ) : Prop :=
  (∃ m n k, Admissible T m n k ∧ s = a*m + b*n + c*k) ∧
  ∀ m n k, Slices T m n k → s ≤ a*m + b*n + c*k

omit [FiniteDimensional F U] [FiniteDimensional F V] [FiniteDimensional F W] in
theorem Optimal.unique (h : Optimal T a b c s) {t : ℝ} (g : Optimal T a b c t) : s=t := by
  obtain ⟨i,j,k,p,rfl⟩ := h.1
  obtain ⟨m,n,l,q,rfl⟩ := g.1
  exact le_antisymm (h.2 _ _ _ q.slices) (g.2 _ _ _ p.slices)

theorem Optimal.floor (h : Optimal T a b c s) : Floor T ⊤ ⊥ a b c s := by
  intro L Y P _ _ hP
  have he : (finrank F V:ℝ)-finrank F Y = finrank F (V ⧸ Y) := by
    exact sub_eq_of_eq_add (by exact_mod_cast Y.finrank_quotient_add_finrank.symm)
  rw [finrank_top,finrank_bot,Nat.cast_zero,sub_zero,he]
  exact h.2 _ _ _ (decomposition T L Y P hP)

private theorem counts_mono {m n k i j l : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hu : m ≤ i) (hv : n ≤ j) (hw : k ≤ l) :
    a*m+b*n+c*k ≤ a*i+b*j+c*l := by
  gcongr

theorem optimal_exists [Fintype F] (T : U →ₗ[F] V →ₗ[F] W)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : ∃ s, Optimal T a b c s := by
  haveI : Finite U := Module.finite_of_finite F
  haveI : Finite V := Module.finite_of_finite F
  haveI : Finite W := Module.finite_of_finite F
  haveI : Finite (Submodule F U) := Finite.of_injective (fun p : Submodule F U => (p : Set U)) SetLike.coe_injective
  haveI : Finite (Submodule F V) := Finite.of_injective (fun p : Submodule F V => (p : Set V)) SetLike.coe_injective
  haveI : Finite (Submodule F W) := Finite.of_injective (fun p : Submodule F W => (p : Set W)) SetLike.coe_injective
  let R := Submodule F U × Submodule F V × Submodule F W
  letI : Fintype R := Fintype.ofFinite _
  let good := fun p : R => ∀ u ∈ p.1, p.2.1.map (T u) ≤ p.2.2
  let cost := fun p : R => a*finrank F (U ⧸ p.1) + b*finrank F (V ⧸ p.2.1) + c*finrank F p.2.2
  have hne : (univ.filter good).Nonempty :=
    ⟨(⊤,⊤,⊤), mem_filter.mpr ⟨mem_univ _,fun _ _ => le_top⟩⟩
  obtain ⟨p,hp,hmin⟩ := exists_min_image _ cost hne
  obtain ⟨i,j,k,h,hi,hj,hk⟩ :=
    admissible_of_subspaces T p.1 p.2.1 p.2.2 (mem_filter.mp hp).2
  refine ⟨_,⟨i,j,k,h,rfl⟩,?_⟩
  intro l m n he
  obtain ⟨L,Y,P,hP,hL,hY,hk'⟩ := he.subspaces
  exact (counts_mono ha hb hc hi hj hk).trans ((hmin (L,Y,P)
    (mem_filter.mpr ⟨mem_univ _,hP⟩)).trans (counts_mono ha hb hc hL hY hk'))

omit [FiniteDimensional F U] [FiniteDimensional F V] [FiniteDimensional F W] in
theorem Optimal.positive (h : Optimal T a b c s) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ht : T ≠ 0) : 0 < s := by
  obtain ⟨i,j,k,g,rfl⟩ := h.1
  by_cases hi : i = 0
  · by_cases hj : j = 0
    · by_cases hk : k = 0
      · subst i j k
        obtain ⟨_,_,_,_,_,_,e⟩ := g.slices
        exact (ht (LinearMap.ext fun x => LinearMap.ext fun y => by simpa using e x y)).elim
      · have : 0 < k := Nat.pos_of_ne_zero hk
        positivity
    · have : 0 < j := Nat.pos_of_ne_zero hj
      positivity
  · have : 0 < i := Nat.pos_of_ne_zero hi
    positivity

variable [Fintype F]
theorem Optimal.scaled (o : Optimal T a b c s) (ha : 0 < a) :
    Floor T ⊤ ⊥ (bits F) (bits F*b/a) (bits F*c/a) (bits F*(s/a)) := by
  intro L Y P hY hZ h
  have he := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (o.floor L Y P hY hZ h) ha.le) (bits_pos F).le
  apply he.trans_eq
  field_simp
  ring
end
end ThreeSlices
