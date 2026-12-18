import Specialize
import Mathlib.Algebra.CharP.Basic
import Mathlib.RingTheory.Localization.AtPrime
import Mathlib.FieldTheory.Finite.Basic

namespace Astra
noncomputable section
open Classical IsLocalRing Finset Module Submodule

lemma over_prime (p : ℕ) (hp : p.Prime) :
    ∃ O : ValuationSubring ℝ, CharP (ResidueField O) p := by
  letI : Fact p.Prime := ⟨hp⟩
  let P := RingHom.ker (Int.castRingHom (ZMod p))
  letI : P.IsPrime := RingHom.ker_isPrime _
  let R := Localization.AtPrime P
  have hn : ∀ y : P.primeCompl, IsUnit (Int.castRingHom ℝ (y : ℤ)) := by
    intro y
    have hne : (y : ℤ) ≠ 0 := by
      intro he
      exact y.property (he.symm ▸ P.zero_mem)
    exact IsUnit.mk0 _ (by simpa using hne)
  let f : R →+* ℝ := IsLocalization.lift hn
  obtain ⟨O,hO,hl⟩ := IsLocalRing.exists_factor_valuationRing f
  let g : R →+* O := f.codRestrict O.toSubring hO
  haveI : IsLocalHom g := hl
  have hn' : ¬ IsUnit (p : R) := by
    have hm : (p : ℤ) ∈ P := by
      change Int.castRingHom (ZMod p) (p : ℤ) = 0
      simp
    have := (IsLocalization.AtPrime.isUnit_to_map_iff R P (p : ℤ)).not.mpr
      (show (p : ℤ) ∉ P.primeCompl from not_not.mpr hm)
    simpa using this
  refine ⟨O,(CharP.charP_iff_prime_eq_zero hp).mpr ?_⟩
  by_contra hc
  apply hn'
  refine @IsLocalHom.map_nonunit R O (R →+* O) _ _ _ g hl (p : R) ?_
  have hunit : IsUnit (p : O) := (residue_ne_zero_iff_isUnit _).mp (by simpa only [map_natCast] using hc)
  have heq : g (p : R) = (p : O) := map_natCast g p
  exact heq.symm ▸ hunit

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]

/-- Apply the same integer matrix over different coefficient fields. -/
def action (K : Type) [Field K] (a : J → I → ℤ) : (I → K) →ₗ[K] (J → K) where
  toFun x j := ∑ i, (a j i : K) * x i
  map_add' x y := by ext; simp [mul_add,sum_add_distrib]
  map_smul' c x := by ext; simp [mul_sum,mul_left_comm]

theorem lift_rank (O : ValuationSubring ℝ) (U : Space I) (a : J → I → ℤ) :
    finrank (ResidueField O) ((reduction O U).map (action (ResidueField O) a)) ≤
    finrank ℝ (U.map (action ℝ a)) := by
  rw [← reduction_dim O (U.map (action ℝ a))]
  apply finrank_mono
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  let y : J → O := fun j => ∑ i, (a j i : O) * x i
  refine ⟨y,⟨entries O x,hx,?_⟩,?_⟩
  · ext j
    simp [entries,y,action]
  · ext j
    simp [reduceVec,y,action,map_sum]

def RankSum (K : Type) [Field K] (A : L → J → I → ℤ) (k b : ℕ) : Prop :=
  ∀ U : Submodule K (I → K), finrank K U = k →
    b ≤ ∑ l, finrank K (U.map (action K (A l)))

/-- The good modular rank sum is required over field extensions, not
just the prime field. The residue field supplied above is one of them. -/
theorem rank_transfer (A : L → J → I → ℤ) {p k b : ℕ} (hp : p.Prime)
    (h : ∀ (K : Type) [Field K] [CharP K p], RankSum K A k b) :
    RankSum ℝ A k b := by
  obtain ⟨O,hO⟩ := over_prime p hp
  letI := hO
  intro U hU
  have hs := h (ResidueField O) (reduction O U) ((reduction_dim O U).trans hU)
  exact hs.trans (sum_le_sum fun l _ => lift_rank O U (A l))

#print axioms rank_transfer
end
end Astra
