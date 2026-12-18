import Specialize
namespace Astra
noncomputable section
open Classical Finset Module Submodule
variable {K : Type} [Field K] {k t : ℕ}

def Leading (v : Fin t → K) (j : Fin t) : Prop :=
  v j ≠ 0 ∧ ∀ i, j < i → v i = 0

/-- Select columns in a subspace with distinct last nonzero coordinates. -/
theorem echelon (U : Submodule K (Fin t → K)) (h : k ≤ finrank K U) :
    ∃ (v : Fin k → Fin t → K) (d : Fin k → Fin t), Function.Injective d ∧
      ∀ i, v i ∈ U ∧ Leading (v i) (d i) := by
  induction k generalizing U with
  | zero =>
    exact ⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ k ih =>
    let T := univ.filter (fun j => ∃ v ∈ U, v j ≠ 0)
    have hne : T.Nonempty := by
      have hu : U ≠ ⊥ := by intro hh; rw [hh,finrank_bot] at h; omega
      obtain ⟨x,hx,hx0⟩ := exists_mem_ne_zero_of_ne_bot hu
      by_contra ht
      apply hx0
      ext j
      exact by_contra fun hn => ht ⟨j,mem_filter.mpr ⟨mem_univ _,x,hx,hn⟩⟩
    let j := T.max' hne
    obtain ⟨x,hx,hx0⟩ := (mem_filter.mp (max'_mem T hne)).2
    have lead : Leading x j := by
      refine ⟨hx0,fun i hi => ?_⟩
      by_contra hz
      have := le_max' T i (mem_filter.mpr ⟨mem_univ _,x,hx,hz⟩)
      exact not_lt_of_ge this hi
    let W := U ⊓ LinearMap.ker (LinearMap.proj j : (Fin t → K) →ₗ[K] K)
    have hdim : finrank K U = finrank K W + 1 := by
      apply step_dimension (show W ≤ U from inf_le_left) _ hx (fun hw => hx0 hw.2)
      intro y hy
      refine ⟨y j / x j,U.sub_mem hy (U.smul_mem _ hx),?_⟩
      change y j - y j / x j * x j = 0
      rw [div_mul_cancel₀ _ hx0,sub_self]
    obtain ⟨v,d,hd,hv⟩ := ih W (by omega)
    have he (i : Fin k) : d i ≠ j := by
      intro eq
      have hh := (hv i).2.1
      rw [eq] at hh
      exact hh (hv i).1.2
    refine ⟨Fin.cons x v,Fin.cons j d,?_,?_⟩
    · intro a b
      cases a using Fin.cases <;> cases b using Fin.cases
      · simp
      · simp [Ne.symm (he _)]
      · simp [he]
      · simp [hd.eq_iff]
    · intro i
      cases i using Fin.cases with
      | zero => simpa using And.intro hx lead
      | succ i => simpa using And.intro (hv i).1.1 (hv i).2

end
end Astra
