import Products

/-! Discard the unused variables after directional differentiation. -/
noncomputable section
namespace Candidate
open MvPolynomial Finset
open scoped Classical
variable {σ τ : Type} (f : σ → τ) (hf : Function.Injective f)

include hf in
theorem restriction_cost {p : Poly τ} {s : ℕ} (h : Costs s p) :
    Costs s (killCompl hf p) := by
  apply map_costs _ _ h
  intro i
  rw [killCompl,aeval_X]
  split
  · exact .input _
  · simpa using Available.scalar (L := ([] : List (Poly σ))) 0

include hf in
theorem rename_restrict (p : Poly τ) :
    rename f (killCompl hf p) = rescale (fun i => if i ∈ Set.range f then 1 else 0) p := by
  have E : (rename f).comp (killCompl (R := ℂ) hf) =
      rescale (fun i => if i ∈ Set.range f then 1 else 0) := by
    apply algHom_ext
    intro i
    rw [AlgHom.comp_apply,rescale,aeval_X]
    by_cases h : i ∈ Set.range f
    · obtain ⟨j,rfl⟩ := h
      rw [← rename_X f j,killCompl_rename_app,rename_X,if_pos (Set.mem_range_self _)]
      simp
    · rw [killCompl,aeval_X,dif_neg h,map_zero,if_neg h,zero_smul]
  exact DFunLike.congr_fun E p

include hf in
theorem restriction_coeff (p : Poly τ) (d : σ →₀ ℕ) :
    coeff d (killCompl hf p) = coeff (Finsupp.mapDomain f d) p := by
  rw [← coeff_rename_mapDomain f hf (killCompl hf p) d,rename_restrict,coeff_rescale]
  suffices mult (fun i => if i ∈ Set.range f then 1 else 0) (Finsupp.mapDomain f d) = 1 by
    rw [this,one_mul]
  induction d using Finsupp.induction with
  | zero => simp [mult]
  | single_add i n d _ _ hd =>
    rw [Finsupp.mapDomain_add,Finsupp.mapDomain_single,mult_add,hd,mul_one]
    rw [mult,Finsupp.prod_single_index]
    · simp
    · exact pow_zero _

end Candidate
