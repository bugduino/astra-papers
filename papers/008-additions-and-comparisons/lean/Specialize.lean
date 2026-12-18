import Counting
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
/-!
The projective transfer in Section 4 can be proved by specialization
at a valuation ring. This proof never reduces arbitrary reals modulo p.
-/
namespace Astra
noncomputable section
open Classical IsLocalRing Finset Module Submodule
variable {K I J : Type} [Field K] [Fintype I] [Fintype J]

lemma step_dimension {X : Type} [AddCommGroup X] [Module K X]
    [FiniteDimensional K X] {W U : Submodule K X}
    (h : W ≤ U) (v : X) (hv : v ∈ U) (hn : v ∉ W)
    (reduce : ∀ x ∈ U, ∃ c : K, x - c • v ∈ W) :
    finrank K U = finrank K W + 1 := by
  have hlt : W < U := lt_of_le_of_ne h fun e => hn (e.symm ▸ hv)
  have hlo := finrank_lt_finrank_of_lt hlt
  have hle : U ≤ W ⊔ K ∙ v := by
    intro x hx
    obtain ⟨c,hc⟩ := reduce _ hx
    exact mem_sup.mpr ⟨_,hc,_,mem_span_singleton.mpr ⟨c,rfl⟩,sub_add_cancel _ _⟩
  have hhi := finrank_mono hle
  have hv0 : v ≠ 0 := by rintro rfl; exact hn W.zero_mem
  have eq := finrank_sup_add_finrank_inf_eq W (K ∙ v)
  rw [finrank_span_singleton hv0] at eq
  omega

variable (O : ValuationSubring K)
abbrev entries (x : I → O) : I → K := fun i => x i
abbrev reduceVec (x : I → O) : I → ResidueField O := fun i => residue O (x i)

def reduction (U : Submodule K (I → K)) :
    Submodule (ResidueField O) (I → ResidueField O) where
  carrier := {y | ∃ x : I → O, entries O x ∈ U ∧ reduceVec O x = y}
  zero_mem' := ⟨0,U.zero_mem,by ext; simp [reduceVec]⟩
  add_mem' := by
    rintro a b ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x+y,U.add_mem hx hy,by ext; simp [reduceVec]⟩
  smul_mem' := by
    rintro r a ⟨x,hx,rfl⟩
    obtain ⟨c,rfl⟩ := residue_surjective r
    exact ⟨c • x,U.smul_mem (c : K) hx,by ext; simp [reduceVec]⟩

lemma normal_pivot {U : Submodule K (I → K)} (hu : U ≠ ⊥) :
    ∃ (i : I) (v : I → O), entries O v ∈ U ∧ v i = 1 := by
  obtain ⟨x,hx,hx0⟩ := exists_mem_ne_zero_of_ne_bot hu
  have hex : ∃ j, x j ≠ 0 := by
    by_contra! h
    exact hx0 (funext h)
  obtain ⟨j,hj⟩ := hex
  obtain ⟨i,_,hm⟩ := univ.exists_max_image (fun k => O.valuation (x k)) ⟨j,mem_univ _⟩
  choose v hv using fun k => (O.valuation_le_iff _ _).mp (hm k (mem_univ _))
  have hi : x i ≠ 0 := by
    intro h
    exact hj ((hv j).symm.trans (by rw [h,mul_zero]))
  have hscale : entries O v = (x i)⁻¹ • x := by
    ext k
    change (v k : K) = (x i)⁻¹ * x k
    rw [← hv k,mul_comm (v k : K),inv_mul_cancel_left₀ hi]
  refine ⟨i,v,hscale.symm ▸ U.smul_mem _ hx,Subtype.ext ?_⟩
  change (v i : K) = 1
  exact mul_right_cancel₀ hi ((hv i).trans (one_mul _).symm)

theorem reduction_dim (U : Submodule K (I → K)) :
    finrank (ResidueField O) (reduction O U) = finrank K U := by
  suffices ∀ n : ℕ, ∀ U : Submodule K (I → K), finrank K U = n →
      finrank (ResidueField O) (reduction O U) = finrank K U from this _ U rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U hn
    by_cases h : U = ⊥
    · subst U
      have he : reduction O (⊥ : Submodule K (I → K)) = ⊥ := by
        apply eq_bot_iff.mpr
        rintro _ ⟨x,hx,rfl⟩
        have hx0 : x = 0 := by
          ext i
          rw [mem_bot] at hx
          exact congrFun hx i
        rw [hx0,mem_bot]
        ext; simp [reduceVec]
      rw [he,finrank_bot,finrank_bot]
    obtain ⟨i,v,hv,hvi⟩ := normal_pivot O h
    let W := U ⊓ LinearMap.ker (LinearMap.proj i : (I → K) →ₗ[K] K)
    have nz : entries O v ∉ W := by
      intro hw
      have hzero : (v i : K) = 0 := hw.2
      simpa [hvi] using hzero
    have hu : finrank K U = finrank K W + 1 := by
      apply step_dimension (show W ≤ U from inf_le_left) _ hv nz
      intro x hx
      refine ⟨x i,U.sub_mem hx (U.smul_mem _ hv),?_⟩
      change x i - x i * (v i : K) = 0
      simp [hvi]
    have hred : reduction O W ≤ reduction O U := by
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨x,hx.1,rfl⟩
    have hv' : reduceVec O v ∉ reduction O W := by
      rintro ⟨x,hx,he⟩
      have hz : x i = 0 := Subtype.ext (show (x i : K) = 0 from hx.2)
      have := congrFun he i
      simp [reduceVec,hz,hvi] at this
    have hc := ih _ (show finrank K W < n by omega) W rfl
    rw [hu,← hc]
    apply step_dimension hred (reduceVec O v) ⟨v,hv,rfl⟩ hv'
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨residue O (x i), x - (x i) • v, ?_, ?_⟩
    · refine ⟨U.sub_mem hx (U.smul_mem (x i : K) hv),?_⟩
      change ((x i - x i * v i : O) : K) = 0
      simp [hvi]
    · ext
      simp [reduceVec]

#print axioms reduction_dim
end
end Astra
