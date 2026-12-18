import Assemble
import BlockIntersection
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace Astra
noncomputable section
open Classical Finset Submodule Module
variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]

lemma exact_dim {R : ℕ} (U : Space I) (h : R ≤ finrank ℝ U) :
    ∃ W : Space I, W ≤ U ∧ finrank ℝ W = R := by
  obtain ⟨f,hf⟩ := exists_linearIndependent_of_le_finrank h
  let V' := span ℝ (Set.range f)
  refine ⟨V'.map U.subtype,U.map_subtype_le V',?_⟩
  rw [finrank_map_subtype_eq]
  exact (finrank_span_eq_card hf).trans (Fintype.card_fin R)

def coord (U : Space I) (i : I) : Dual ℝ U :=
  (LinearMap.proj i : V I →ₗ[ℝ] ℝ).domRestrict U

def view (U : Space I) (p : J → I) : Submodule ℝ (Dual ℝ U) :=
  LinearMap.range ((readList p).domRestrict U).dualMap

lemma view_dim (U : Space I) (p : J → I) :
    finrank ℝ (view U p) = finrank ℝ (U.map (readList p)) := by
  rw [view,LinearMap.finrank_range_dualMap_eq_finrank_range,LinearMap.range_domRestrict]

lemma in_view (U : Space I) {p : J → I} {i : I} (h : i ∈ Set.range p) :
    coord U i ∈ view U p := by
  obtain ⟨j,rfl⟩ := h
  exact ⟨LinearMap.proj j,rfl⟩

/-- A tuple is marked when some vector outside H survives in every
associated subspace modulo H. -/
def Marked {M : Type} [AddCommGroup M] [Module ℝ M]
    (W : L → Submodule ℝ M) (H : Submodule ℝ M) {d : ℕ} (a : Fin d → L) : Prop :=
  ∃ x : M, x ∉ H ∧ ∀ j, x ∈ W (a j) ⊔ H

/-- A finite sampler property for the lists. The count on the left side
of the premise is the ordered count, with replacement. -/
def Samples {d : ℕ} (labels : I → Fin d → L) (R k δ : ℕ) : Prop :=
  ∀ (U : Space I), finrank ℝ U = R →
    ∀ (W : L → Submodule ℝ (Dual ℝ U)), (∀ i, finrank ℝ (W i) ≤ k) →
    ∀ H : Submodule ℝ (Dual ℝ U), finrank ℝ H ≤ 2*k →
      2^d * BlockIntersection.bad W H d ⊤ ≤ (Fintype.card L : ℤ)^d * R →
      (univ.filter fun i => Marked W H (labels i)).card < δ

lemma escape {U : Space I} (H : Submodule ℝ (Dual ℝ U)) (h : finrank ℝ H < finrank ℝ U) :
    ∃ x ∈ U, x ≠ 0 ∧ ∀ i, coord U i ∈ H → x i = 0 := by
  have he := Subspace.finrank_add_finrank_dualCoannihilator_eq H
  have hne : H.dualCoannihilator ≠ ⊥ := by
    intro heq
    rw [heq,finrank_bot] at he
    omega
  obtain ⟨x,hx,hx'⟩ := exists_mem_ne_zero_of_ne_bot hne
  refine ⟨x.val,x.property,fun hh => hx' (Subtype.ext hh),?_⟩
  intro i hi
  exact (mem_dualCoannihilator x).mp hx _ hi

/-- A sampler and the list incidence relation imply spreading for all
real coefficient spaces, even when the space is chosen after the lists. -/
theorem spread_of_samples [Nonempty L] {R k δ d : ℕ}
    (p : L → J → I) (labels : I → Fin d → L)
    (inc : ∀ i j, i ∈ Set.range (p (labels i j)))
    (gap : 2*k < R) (sampled : Samples labels R k δ) : Spreads p R k δ := by
  intro U hu dist
  obtain ⟨W,hw,hd⟩ := exact_dim U hu
  by_contra! hsmall
  let A := fun i => view W (p i)
  have hlo : ∀ i, finrank ℝ (A i) ≤ k := by
    intro i
    rw [show A i = view W (p i) from rfl,view_dim]
    exact (finrank_mono (map_mono hw)).trans (hsmall i).le
  obtain ⟨H,hH,hcount⟩ := BlockIntersection.independent_intersection A k hlo
  have hc := hcount d
  rw [Subspace.dual_finrank_eq,hd] at hc
  have hm := sampled W hd A hlo H hH hc
  obtain ⟨x,hx,hx',hz⟩ := escape H (by omega)
  have hin : (univ.filter fun i => x i ≠ 0) ⊆
      (univ.filter fun i => Marked A H (labels i)) := by
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,coord W i,fun h => (mem_filter.mp hi).2 (hz i h),?_⟩
    intro j
    exact mem_sup_left (in_view W (inc i j))
  exact not_lt_of_ge ((dist _ (hw hx) hx').trans (card_le_card hin)) hm

#print axioms spread_of_samples
end
end Astra
