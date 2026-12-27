import Agreement.Bilinear
import Agreement.TracePair
import Agreement.Residual

namespace Agreement
noncomputable section
open Finset Module
open scoped Matrix Classical
variable {F Y : Type} [Field F] [AddCommGroup Y] [Module F Y] {n : ℕ}

def Triple (D S C : Submodule F (Mat F n)) (b : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (l m z : I → (Mat F n →ₗ[F] F)),
    (Fintype.card I : ℝ) ≤ b ∧
    ∀ A ∈ D, ∀ X ∈ S, ∀ Z ∈ C,
      Matrix.trace (A*X*Z) = ∑ i, l i A * m i X * z i Z

variable {D S C : Submodule F (Mat F n)} {b : ℝ}

theorem Triple.cycle (h : Triple D S C b) : Triple S C D b := by
  obtain ⟨I,fi,l,m,z,hb,eq⟩ := h
  refine ⟨I,fi,m,z,l,hb,?_⟩
  intro X hx Z hz A ha
  rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,eq A ha X hx Z hz]
  exact sum_congr rfl fun i _ => by ring

theorem to_trace (π : Mat F n →ₗ[F] Y) (sur : Function.Surjective π)
    (h : Scheme D S (fun A X => π (A*X)) b) : Triple D S (orth (LinearMap.ker π)) b := by
  obtain ⟨I,fi,l,m,z,hb,eq⟩ := h
  obtain ⟨u,hu⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
  refine ⟨I,fi,l,m,fun i => traceDual F n (u (z i)),hb,?_⟩
  intro A ha X hx Z hz
  have he : A*X - u (π (A*X)) ∈ LinearMap.ker π := by
    have e : π (u (π (A*X))) = π (A*X) := DFunLike.congr_fun hu _
    rw [LinearMap.mem_ker,map_sub,e,sub_self]
  have e := (mem_orth _ _).mp hz _ he
  rw [sub_mul,Matrix.trace_sub,sub_eq_zero] at e
  have e' : π (A*X) = _ := eq A ha X hx
  rw [e,e',map_sum,sum_mul,Matrix.trace_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_mul_assoc,Matrix.trace_smul,smul_eq_mul,traceDual_apply,Matrix.trace_mul_comm]

theorem from_trace (h : Triple (F:=F) (n:=n) ⊤ ⊤ ⊤ b) :
    Scheme (⊤ : Submodule F (Mat F n)) ⊤ (fun A X => A*X) b := by
  obtain ⟨I,fi,l,m,z,hb,eq⟩ := h
  refine ⟨I,fi,l,m,fun i => (traceDual F n).symm (z i),hb,?_⟩
  intro A _ X _
  apply (traceDual F n).injective
  rw [map_sum]
  simp_rw [map_smul,LinearEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro Z
  rw [traceDual_apply,Matrix.trace_mul_comm,eq A trivial X trivial Z trivial]
  simp [LinearMap.sum_apply]

/-- Restrict both remaining arguments simultaneously for every copy. -/
theorem restrict_all {j : ℕ} (T : Fin j → (Mat F n →ₗ[F] Mat F n))
    (U : Submodule F (Mat F n)) :
    ∃ V : Submodule F (Mat F n),
      n*n ≤ finrank F V + j*(n*n-finrank F U) ∧ ∀ x ∈ V, ∀ i, T i x ∈ U := by
  let L : Mat F n →ₗ[F] (Fin j → Mat F n ⧸ U) := LinearMap.pi fun i => U.mkQ.comp (T i)
  refine ⟨LinearMap.ker L,?_,?_⟩
  · have hh := U.finrank_quotient_add_finrank
    rw [dimMat] at hh
    have hd := L.finrank_range_add_finrank_ker
    rw [dimMat] at hd
    have hr := (LinearMap.range L).finrank_le
    rw [finrank_pi_fintype,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
      show finrank F (Mat F n ⧸ U) = n*n-finrank F U by omega] at hr
    omega
  · intro x hx i
    have he : U.mkQ (T i x) = 0 := congrFun (show L x = 0 from hx) i
    exact (Submodule.Quotient.mk_eq_zero U).mp he

end
end Agreement
