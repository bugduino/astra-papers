import Agreement.Selection

namespace Agreement
noncomputable section
open Finset Module
open scoped Classical
variable {F V Y : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup Y] [Module F Y] {n w : ℕ}

theorem extend_coordinates {I : Type} [Fintype I] (v : I → V) (hv : LinearIndependent F v) :
    ∃ u : I → (V →ₗ[F] F), ∀ A ∈ Submodule.span F (Set.range v),
      ∑ i, u i A • v i = A := by
  let D := Submodule.span F (Set.range v)
  let b := Basis.span hv
  obtain ⟨p,hp⟩ := D.subtype.exists_leftInverse_of_injective D.ker_subtype
  refine ⟨fun i => (b.coord i).comp p, ?_⟩
  intro A h
  have he : p A = ⟨A,h⟩ := DFunLike.congr_fun hp (⟨A,h⟩ : D)
  have he' := congrArg D.subtype (b.sum_repr (p A))
  rw [map_sum] at he'
  simp only [map_smul,Submodule.subtype_apply,b,Basis.span_apply] at he'
  exact he'.trans (congrArg Subtype.val he)

theorem section_on_range (L : V →ₗ[F] Y) :
    ∃ f : Y →ₗ[F] V, ∀ y ∈ LinearMap.range L, L (f y) = y := by
  obtain ⟨i,hi⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  obtain ⟨p,hp⟩ := (LinearMap.range L).subtype.exists_leftInverse_of_injective
    (LinearMap.range L).ker_subtype
  refine ⟨i.comp p, ?_⟩
  intro y h
  have h₁ : p y = ⟨y,h⟩ := DFunLike.congr_fun hp (⟨y,h⟩ : LinearMap.range L)
  have h₂ : L.rangeRestrict (i (p y)) = p y := DFunLike.congr_fun hi _
  exact congrArg Subtype.val (h₂.trans h₁)

abbrev LiftSpace (F : Type) (n w : ℕ) := Mat F n × (Fin w → F)
namespace Predictor
variable (P : Predictor F Y n w) (π : Mat F n →ₗ[F] Y)
def graph (X : Mat F n) : LiftSpace F n w := (X,fun i => P.g i X)
def err (A B : Mat F n) : LiftSpace F n w →ₗ[F] Y :=
  (π.comp (LinearMap.mulLeft F (A-B))).comp (LinearMap.fst _ _ _) -
  ∑ i : Fin w, ((LinearMap.proj i).comp (LinearMap.snd F (Mat F n) (Fin w → F))).smulRight
    ((P.f i A - P.f i B) • P.C i)

theorem err_eq (A B : Mat F n) (z : LiftSpace F n w) :
    P.err π A B z = π ((A-B)*z.1) - ∑ i, ((P.f i A - P.f i B)*z.2 i) • P.C i := by
  simp only [err,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.mulLeft_apply,
    LinearMap.fst_apply,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply,
    LinearMap.snd_apply,smul_smul,mul_comm (z.2 _)]

theorem err_fiber (A B X : Mat F n) (hb : P.hit π B X) (ha : P.hit π A X) :
    P.err π A B (P.graph X) = P.left A - P.left B := by
  unfold hit eval at ha hb
  rw [err_eq, sub_mul, map_sub]
  simp only [graph, ← ha, ← hb]
  simp only [graph,sub_mul,sub_smul,sum_sub_distrib]
  abel

theorem error_forms (U : Submodule F (LiftSpace F n w)) (B : Mat F n) :
    ∃ (m : Fin w → (Mat F n →ₗ[F] F)) (E : Mat F n → (Mat F n →ₗ[F] Y)),
      (∀ A, finrank F (LinearMap.range (E A)) ≤
        finrank F (LinearMap.range ((P.err π A B).domRestrict U))) ∧
      ∀ A X, X ∈ U.map (LinearMap.fst F _ _) →
        π ((A-B)*X) = (∑ i, ((P.f i A-P.f i B) * m i X) • P.C i) + E A X := by
  let L := (LinearMap.fst F (Mat F n) (Fin w → F)).domRestrict U
  obtain ⟨f,hf⟩ := section_on_range L
  let M := (LinearMap.snd F (Mat F n) (Fin w → F)).comp (U.subtype.comp f)
  refine ⟨fun i => (LinearMap.proj i).comp M,
    fun A => ((P.err π A B).domRestrict U).comp f, fun A => section_rank U _ f, ?_⟩
  intro A X h
  have he : (f X).val.1 = X := hf X (by unfold L; rw [LinearMap.range_domRestrict]; exact h)
  change π ((A-B)*X) = (∑ i, ((P.f i A-P.f i B)*(f X).val.2 i) • P.C i) + P.err π A B (f X).val
  rw [err_eq,he,add_sub_cancel]

end Predictor
end
end Agreement
