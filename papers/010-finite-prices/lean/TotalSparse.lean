import Local
import Columns
namespace Astra.Finite
noncomputable section
open Classical Finset Module Submodule MvPolynomial
variable {I : Type} [Fintype I] {z h k : ℕ}

abbrev Raw (I : Type) (z : ℕ) := Fin z → V I
def density (B : Raw I z) := ∑ i, (univ.filter fun j => B j i ≠ 0).card
def Enters (B : Raw I z) (v : V I) := v ∈ span ℝ (Set.range B)
def Limit (D : Set (V I)) (z h k : ℕ) :=
  ∀ B : Raw I z, density B ≤ h → ∀ U : Space I, U ≤ span ℝ (Set.range B) →
    (∀ v ∈ U, ∀ a ∈ D, form v a = 0) → finrank ℝ U < k

abbrev Params (z h k : ℕ) := (Fin k × Fin z) ⊕ Fin h
abbrev Pattern (I : Type) (z h : ℕ) := Fin h → I × Fin z

def component (p : Pattern I z h) (i : Fin k) (j : I) : Poly (Params z h k) :=
  ∑ r : Fin h, if (p r).1 = j then X (Sum.inl (i,(p r).2)) * X (Sum.inr r) else 0

lemma component_deg (p : Pattern I z h) (i : Fin k) (j : I) :
    (component p i j).totalDegree ≤ 2 := by
  apply totalDegree_finsetSum_le
  intro r _
  split
  · exact (totalDegree_mul _ _).trans (by simp)
  · simp

lemma density_eq (B : Raw I z) :
    density B = (univ.filter fun p : I × Fin z => B p.2 p.1 ≠ 0).card := by
  simp only [density,card_filter,Fintype.sum_prod_type]

lemma parametrize [Nonempty I] (hz : 0 < z) (B : Raw I z) (hs : density B ≤ h)
    (v : Fin k → V I) (hv : ∀ i, Enters B (v i)) :
    ∃ (p : Pattern I z h) (x : V (Params z h k)),
      ∀ i j, eval x (component p i j) = v i j := by
  haveI : Nonempty (Fin z) := ⟨⟨0,hz⟩⟩
  have hex (i : Fin k) : ∃ c : V (Fin z), ∑ j, c j • B j = v i :=
    (mem_span_range_iff_exists_fun ℝ).mp (hv i)
  choose c hn using hex
  let f (u : I × Fin z) := B u.2 u.1
  let S := univ.filter (fun u => f u ≠ 0)
  rw [density_eq] at hs
  obtain ⟨p,y,hy⟩ := slots f S hs
  let x : V (Params z h k) := Sum.elim (fun a => c a.1 a.2) y
  refine ⟨p,x,?_⟩
  intro i j
  let r (u : I × Fin z) := if u.1 = j then c i u.2 else 0
  have h0 : ∑ u ∈ S, r u * f u = ∑ u, r u * f u :=
    sum_subset (filter_subset _ _) fun a ha ha' =>
      mul_eq_zero_of_right _ (not_not.mp (fun h => ha' (mem_filter.mpr ⟨ha,h⟩)))
  have he := (hy r).trans h0
  have hh := congrFun (hn i) j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hh
  simp only [component,map_sum,apply_ite (eval x),map_mul,eval_X,x,Sum.elim_inl,Sum.elim_inr,map_zero]
  simpa [r,f,ite_mul,Fintype.sum_prod_type,← hh] using he

end
end Astra.Finite
