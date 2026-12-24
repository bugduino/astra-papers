import Stationary
import Transfer

/-! Transport the two-index circuit model of 551 to the full row
model, without changing its degree, gate count or summand count. -/
noncomputable section
namespace Candidate
open Finset MvPolynomial
open scoped Classical
variable {S R Q : Type} [Fintype R] [Fintype S]

def reindex (e : S ≃ R) (x : ArrayOn S Q) : ArrayOn R Q := fun a => x (a ∘ e)

theorem measured_reindex (e : S ≃ R) (p : Poly (S × Q)) :
    measured (rename (e.prodCongr (Equiv.refl Q)) p) = reindex e (measured p) := by
  ext1 a
  let f := e.prodCongr (Equiv.refl Q)
  have he : Finsupp.mapDomain f (label (a ∘ e)) = label a := by
    change Finsupp.mapDomain.addMonoidHom f (label (a ∘ e)) = _
    rw [label,map_sum,label,← Equiv.sum_comp e]
    apply sum_congr rfl
    intro i _
    change Finsupp.mapDomain f _ = _
    rw [Finsupp.mapDomain_single]
    rfl
  have E := coeff_rename_mapDomain f f.injective p (label (a ∘ e))
  rw [he] at E
  exact E

theorem reindex_cost (e : S ≃ R) (s L : ℕ) :
    Set.MapsTo (reindex (Q := Q) e) (closure {x | Arithmetic s L x})
      (closure {x | Arithmetic s L x}) := by
  apply Set.MapsTo.closure
  · intro x hx
    obtain ⟨ι,fi,p,hl,hp,E⟩ := hx
    refine ⟨ι,fi,fun i => rename (e.prodCongr (Equiv.refl Q)) (p i),hl,
      fun i => costs_rename _ (hp i),?_⟩
    intro a
    simp only [measured_reindex, reindex,E]
  · exact continuous_pi fun _ => continuous_apply _

variable [DecidableEq R]
def pairLabels (I : Finset R) : (R → Q) ≃ ((I → Q) × (↥Iᶜ → Q)) where
  toFun a := (readRows I a,readRows Iᶜ a)
  invFun z := mergeRows I z.1 z.2
  left_inv a := by
    funext i
    by_cases h : i ∈ I <;> simp [mergeRows,h,readRows]
  right_inv := by
    rintro ⟨a,b⟩
    exact Prod.ext (merge_left I a b) (merge_right I a b)

def pairRows (I : Finset R) : (↥I ⊕ ↥Iᶜ) ≃ R where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun i := if h : i ∈ I then Sum.inl ⟨i,h⟩ else Sum.inr ⟨i,mem_compl.mpr h⟩
  left_inv := by
    rintro (i|i)
    · simp [i.property]
    · simp [mem_compl.mp i.property]
  right_inv i := by
    by_cases h : i ∈ I <;> simp [h]

theorem pair_cost (I : Finset R) (s L : ℕ) :
    Set.MapsTo (fun x => x ∘ pairLabels I) (closure (sums ↥I ↥Iᶜ Q s L))
        (closure {y | Arithmetic s L y}) := by
  apply Set.MapsTo.closure
  · intro x hx
    obtain ⟨ι,fi,p,hl,hp,E⟩ := hx
    refine ⟨ι,fi,fun i => rename ((pairRows I).prodCongr (Equiv.refl Q)) (p i),hl,
      fun i => costs_rename _ (hp i),?_⟩
    intro a
    simp only [measured_reindex, reindex,Function.comp_apply,E,table]
    apply sum_congr rfl
    intro i _
    congr 1
    funext j
    cases j <;> rfl
  · exact continuous_pi fun _ => continuous_apply _

end Candidate
