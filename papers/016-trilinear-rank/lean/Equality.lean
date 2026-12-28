import MainBounds
import Spectrum
import Structure16
import NormalForm
import Fibers16

/-! Theorem 3.2. Compare the rank counts on a sequence tending to zero.
    The price floor then forces disjoint blocks for independent minima. -/
namespace ThreeSlices
noncomputable section
open Finset Module
open scoped Classical
variable {F V W U : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [AddCommGroup U] [Module F U]
variable {T : U →ₗ[F] V →ₗ[F] W} {X : Submodule F V} {Z : Submodule F W}
variable [Fintype F] [Fintype U] [FiniteDimensional F U] [FiniteDimensional F V]
  [FiniteDimensional F W] {a b c s x : ℝ}

omit [Field F] in
theorem bits_binary (hq : Fintype.card F = 2) : bits F = 1 := by
  rw [bits,hq,Nat.cast_ofNat,div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']

theorem classify (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (o : Optimal T a b c s)
    (hx : 0 < x) (hx1 : x < 1) (ht : T ≠ 0)
    (he : momentAt T a b c x = hh x ^ (bits F*(s/a))) :
    Fintype.card F = 2 ∧ ∃ k : ℕ, 0 < k ∧ b = a/k ∧ c = a/k ∧ BlockForm T (rk T) k := by
  have hn := fun h => (weighted_strict ha hb hc o hx hx1 ht h).ne he
  have hq : Fintype.card F = 2 := by
    have := Fintype.one_lt_card (α:=F)
    have h := not_lt.mp (fun h => hn (.inl h))
    omega
  have hbc : b = c := by_contra fun h => hn (.inr h)
  subst c
  have hbits := bits_binary hq
  have f := o.scaled ha
  rw [momentAt_eq] at he
  have hp := bits_pos F
  have hi := eq_iterate (by positivity) (by positivity) f hx hx1 he
  have he' (n : ℕ) :
      av (fun u => (x^(2^n:ℕ)) ^ (b/a * (rk (T u):ℝ))) = hh (x^(2^n:ℕ))^(s/a) := by
    have hn := hi n
    unfold gen weight at hn
    simpa only [hit_full,hbits,one_mul,add_self_div_two] using hn
  obtain ⟨hd,_,hmin,_⟩ := spectrum (fun u => rk (T u)) (div_pos hb ha)
    (zero_full T hq) hx hx1 he'
  have ht' : 0 < rk T := Nat.pos_of_ne_zero (fun e =>
    ht (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp e)))
  obtain ⟨k,hk,hb',hc'⟩ := hmin ht'
  have hkr : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have hr : b/a = (k:ℝ)⁻¹ := by rwa [← one_div,eq_div_iff hkr.ne']
  have heq : b = a/k := by
    rw [eq_div_iff hkr.ne']
    field_simp at hb'
    exact hb'
  simp only [hbits,one_mul,hd,hr] at f
  obtain ⟨A,hA,hI,hS⟩ := minima_basis (LinearMap.range T) k hk hq
    (fiber_card_eq T (rk T) k hc') (subspace_lower T k hk f)
  exact ⟨hq,k,hk,heq,heq,BlockForm.of_basis A hA hI hS⟩

omit [Fintype U] in
theorem block_optimal {k : ℕ} (H : BlockForm T (rk T) k) (hk : 0 < k) (ha : 0 < a) :
    Optimal T a (a/k) (a/k) (a*rk T) := by
  refine ⟨⟨_,_,_,(admissible_first T).1,by simp⟩,?_⟩
  intro m n l e
  obtain ⟨L,Y,P,hP,hL,hY,hZ⟩ := e.subspaces
  have bnd := (H.lower L Y P hP).trans
    (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left k hL) hY) hZ)
  have he : (k:ℝ)*rk T ≤ k*m + n + (l:ℝ) := by exact_mod_cast bnd
  have t := mul_le_mul_of_nonneg_left he (show 0 ≤ a/k by positivity)
  have hw : a/k*k = a := div_mul_cancel₀ _ (by positivity)
  linarith only [t,congrArg (· * (rk T:ℝ)) hw,congrArg (· * (m:ℝ)) hw]

/-- At every interior point, equality is exactly the binary block case.
    The parameter d is intrinsically the dimension of the matrix image. -/
theorem equality_iff (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (o : Optimal T a b c s)
    (hx : 0 < x) (hx1 : x < 1) (ht : T ≠ 0) :
    momentAt T a b c x = hh x ^ (bits F*(s/a)) ↔
    Fintype.card F = 2 ∧ ∃ k : ℕ, 0 < k ∧ b = a/k ∧ c = a/k ∧ BlockForm T (rk T) k := by
  refine ⟨classify ha hb hc o hx hx1 ht,?_⟩
  rintro ⟨hq,k,hk,rfl,rfl,H⟩
  have he := o.unique (block_optimal H hk ha)
  have e : a / (k:ℝ) / a = (k:ℝ)⁻¹ := by field_simp; ring
  rw [momentAt_eq,bits_binary hq,one_mul,one_mul,e,add_self_div_two,he,
    mul_div_cancel_left₀ _ ha.ne']
  exact H.moment hq hk x

end
end ThreeSlices
