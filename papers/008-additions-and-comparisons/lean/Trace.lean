import Gram
import Overlap
namespace Astra
noncomputable section
open Classical Finset Module Submodule Matrix MvPolynomial
variable {L : Type} [Fintype L] {R d : ℕ}

abbrev MarkVars (L : Type) (R : ℕ) := L × Fin R × Fin R
def stack (R : ℕ) (e : Fin d → L) :
    Matrix (Fin d × Fin R) (Fin R) (Poly (MarkVars L R)) :=
  Matrix.of fun i j => X (e i.1,i.2,j)

def markPoly (R : ℕ) (e : Fin d → L) : Poly (MarkVars L R) :=
  ((stack R e)ᵀ * stack R e).det

lemma mark_degree (e : Fin d → L) : (markPoly R e).totalDegree ≤ R*2 := by
  unfold markPoly
  refine (poly_det_degree _ (D:=2) ?_).trans (by simp)
  intro i j
  rw [Matrix.mul_apply]
  apply totalDegree_finsetSum_le
  intro a _
  exact (totalDegree_mul _ _).trans (by simp [stack])

lemma gram_singular {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (M : Matrix α β ℝ) :
    (Mᵀ * M).det = 0 ↔ ∃ x : V β, x ≠ 0 ∧ M *ᵥ x = 0 := by
  rw [← not_iff_not,← ne_eq,← isUnit_iff_ne_zero,← isUnit_iff_isUnit_det,
    ← mulVec_injective_iff_isUnit]
  change Function.Injective (Mᵀ * M).mulVecLin ↔ _
  rw [← LinearMap.ker_eq_bot,ker_mulVecLin_transpose_mul_self,LinearMap.ker_eq_bot']
  exact ⟨fun h ⟨x,hx,hx'⟩ => hx (h x hx'),fun h x hx => by_contra fun hn => h ⟨x,hn,hx⟩⟩

lemma mark_eval (e : Fin d → L) (A : L → Matrix (Fin R) (Fin R) ℝ) :
    eval (fun a => A a.1 a.2.1 a.2.2) (markPoly R e) = 0 ↔
      ∃ x : V (Fin R), x ≠ 0 ∧ ∀ j, A (e j) *ᵥ x = 0 := by
  let z : MarkVars L R → ℝ := fun a => A a.1 a.2.1 a.2.2
  let M : Matrix (Fin d × Fin R) (Fin R) ℝ := Matrix.of fun i j => A (e i.1) i.2 j
  have he : ((stack R e)ᵀ * stack R e).map (eval z) = Mᵀ * M := by
    ext a b
    simp [Matrix.mul_apply,map_sum,stack,z,M]
  unfold markPoly
  rw [RingHom.map_det]
  change (((stack R e)ᵀ * stack R e).map (eval z)).det = 0 ↔ _
  rw [he,gram_singular]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  exact ⟨fun h j => funext (fun i => congrFun h (j,i)),
         fun h => funext (fun i => congrFun (h i.1) i.2)⟩

variable {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

lemma code_kernel (f : E ≃ₗ[ℝ] V (Fin R)) (S : Submodule ℝ E) :
    ∃ A : Matrix (Fin R) (Fin R) ℝ, ∀ x, A *ᵥ x = 0 ↔ f.symm x ∈ S := by
  obtain ⟨T,ht⟩ := S.exists_isCompl
  let g := f.toLinearMap.comp (T.subtype.comp ((T.linearProjOfIsCompl S ht.symm).comp f.symm.toLinearMap))
  refine ⟨LinearMap.toMatrix' g,fun x => ?_⟩
  change Matrix.toLin' (LinearMap.toMatrix' g) x = 0 ↔ _
  rw [Matrix.toLin'_toMatrix']
  simp [g,linearProjOfIsCompl_apply_eq_zero_iff]

/-- Every quotient marking, including those from quotients of different
dimensions, is represented on the same polynomial parameter space. -/
theorem mark_code (hd : 0 < d) (hr : finrank ℝ E = R)
    (W : L → Submodule ℝ E) (H : Submodule ℝ E) :
    ∃ z : V (MarkVars L R), ∀ e : Fin d → L, Marked W H e ↔ eval z (markPoly R e) = 0 := by
  let f := LinearEquiv.ofFinrankEq (R:=ℝ) E (V (Fin R)) (by simp [V,hr])
  obtain ⟨T,ht⟩ := H.exists_isCompl
  choose A ha using fun i => code_kernel f ((W i ⊔ H) ⊓ T)
  refine ⟨fun a => A a.1 a.2.1 a.2.2,fun e => ?_⟩
  rw [mark_eval e A]
  constructor
  · rintro ⟨x,hx,h⟩
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_sup.mp (show x ∈ H ⊔ T by rw [ht.sup_eq_top]; trivial)
    have hne : z ≠ 0 := by rintro rfl; simp [hy] at hx
    refine ⟨f z,by simpa using hne,fun j => (ha _ _).mpr ?_⟩
    rw [LinearEquiv.symm_apply_apply]
    exact ⟨by simpa using sub_mem (h j) (mem_sup_right hy),hz⟩
  · rintro ⟨x,hx,h⟩
    refine ⟨f.symm x,?_,fun j => ((ha _ _).mp (h j)).1⟩
    intro hy
    have hz : f.symm x ∈ H ⊓ T := ⟨hy,((ha _ _).mp (h ⟨0,hd⟩)).2⟩
    rw [ht.inf_eq_bot,mem_bot] at hz
    exact hx (by simpa using hz)

#print axioms mark_code
end
end Astra
