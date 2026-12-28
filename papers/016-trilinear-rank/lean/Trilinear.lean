import Lift
import Equality
import BlocksSharp
import CharBias

/-! Statements in the scalar trilinear language of the article. -/
namespace ThreeSlices
noncomputable section
open Finset Module
open scoped Classical
variable {F V W U : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [AddCommGroup U] [Module F U]

/-- The nonzero part of the tensor has the indicated coordinates. Surjectivity
on each side permits extra unused coordinates but forbids missing blocks. -/
def TriBlocks (T : U →ₗ[F] V →ₗ[F] Dual F W) (d k : ℕ) :=
  ∃ (p : U →ₗ[F] (Fin d → F)) (q : V →ₗ[F] (Fin d × Fin k → F))
      (r : W →ₗ[F] (Fin d × Fin k → F)),
    Function.Surjective p ∧ Function.Surjective q ∧ Function.Surjective r ∧
    ∀ u v w, T u v w = ∑ i, p u i * ∑ j, q v (i,j) * r w (i,j)

variable {T : U →ₗ[F] V →ₗ[F] Dual F W} {d k : ℕ}

theorem triBlocks_iff [FiniteDimensional F W] : TriBlocks T d k ↔ BlockForm T d k := by
  let R := Fin d × Fin k → F
  let e : R ≃ₗ[F] Dual F R := (Pi.basisFun F (Fin d × Fin k)).dualBasis.equivFun.symm
  have he (u : Fin d → F) (v w : R) :
      e (fun i => u i.1 * v i) w = ∑ i, u i * ∑ j, v (i,j) * w (i,j) := by
    unfold e
    rw [Basis.equivFun_symm_apply, LinearMap.sum_apply, Fintype.sum_prod_type]
    simp [R,Pi.basisFun_repr,mul_sum,mul_assoc]
  constructor
  · rintro ⟨p,q,r,hp,hq,hr,H⟩
    refine ⟨p,q,r.dualMap.comp e.toLinearMap,hp,hq,
      (LinearMap.dualMap_injective_of_surjective hr).comp e.injective,?_⟩
    intro u v
    exact LinearMap.ext (fun w => (H u v w).trans (he (p u) (q v) (r w)).symm)
  · rintro ⟨p,q,r,hp,hq,hr,H⟩
    let l := r.dualMap.comp (evalEquiv F W).toLinearMap
    let z := e.symm.toLinearMap.comp l
    have hs : Function.Surjective z :=
      e.symm.surjective.comp ((LinearMap.dualMap_surjective_of_injective hr).comp
        (evalEquiv F W).surjective)
    refine ⟨p,q,z,hp,hq,hs,?_⟩
    intro u v w
    have hsym (x y : R) : e x y = e y x := by
      unfold e
      unfold R at x y
      rw [Basis.equivFun_symm_apply,LinearMap.sum_apply]
      rw [Basis.equivFun_symm_apply,LinearMap.sum_apply]
      apply sum_congr rfl
      intro i _
      simp [R,Pi.basisFun_repr,mul_comm]
    rw [H,← he,hsym]
    have hzw : e (z w) = l w := e.apply_symm_apply _
    rw [hzw]
    rfl

variable [Fintype F] [Fintype U] [FiniteDimensional F U] [FiniteDimensional F V]
  [FiniteDimensional F W] {a b c s x : ℝ}

/-- The entire equivalence for scalar forms, with independent choices of
    coordinates on the three arguments. -/
theorem trilinear_equality (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (o : Optimal T a b c s)
    (hx : 0 < x) (hx1 : x < 1) (ht : T ≠ 0) :
    momentAt T a b c x = hh x ^ (bits F*(s/a)) ↔
    Fintype.card F = 2 ∧ ∃ k : ℕ, 0 < k ∧ b = a/k ∧ c = a/k ∧ TriBlocks (W:=W) T (rk (F:=F) (V:=U) (W:=V →ₗ[F] Dual F W) T) k := by
  simp_rw [triBlocks_iff]
  exact equality_iff ha hb hc o hx hx1 ht

/-- The Hölder estimate really improves the bound, irrespective of how
    small the price difference is. -/
theorem improved_price (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (o : Optimal T a b c s)
    (hx : 0 < x) (hx1 : x < 1) (hs : 0 < s) (hne : b ≠ c) :
    ∃ p : ℝ, 1 < p ∧ momentAt T a b c x ≤
      hBase x (hMean x p) (hMean x (p/(p-1))) ((b-c)/(b+c)) ^ (bits F*(s/a)/2) ∧
      hBase x (hMean x p) (hMean x (p/(p-1))) ((b-c)/(b+c)) ^ (bits F*(s/a)/2) <
        hh x ^ (bits F*(s/a)) := by
  have he : (b-c)/(b+c) ≠ 0 := div_ne_zero (sub_ne_zero.mpr hne) (add_pos hb hc).ne'
  obtain ⟨p,hp,H⟩ := hBase_improves_rpow hx hx1 he (mul_pos (bits_pos F) (div_pos hs ha))
  exact ⟨p,hp,unequal_bound ha hb hc o hx hx1 hp,H⟩

variable [Fintype V] [Fintype W]

/-- All three choices of first direction bound the same optimum. -/
theorem three_prices (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (o : Optimal T a b c s) :
    s ≤ min (a*arank T / priceDen a b c)
       (min (b*arank T / priceDen b a c) (c*arank T / priceDen c a b)) := by
  refine le_min (price_bound ha hb hc o).1 (le_min ?_ ?_)
  · obtain ⟨u,h⟩ := optimal_exists T.flip hb.le ha.le hc.le
    have H := (price_bound hb ha hc h).1
    rw [arank_flip] at H
    obtain ⟨i,j,k,h',rfl⟩ := h.1
    exact le_trans (o.2 j i k h'.flip.slices) (by rwa [add_comm (a * j)])
  · obtain ⟨u,h⟩ := optimal_exists (LinearMap.lflip.comp T).flip hc.le ha.le hb.le
    have H := (price_bound hc ha hb h).1
    rw [arank_flip,arank_flip_last] at H
    obtain ⟨i,j,k,h',rfl⟩ := h.1
    exact le_trans (o.2 j k i h'.flip.flip_last.slices) (by linarith only [H])

end
end ThreeSlices
