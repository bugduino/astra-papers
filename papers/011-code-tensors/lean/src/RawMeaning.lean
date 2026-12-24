import RawTrace

/-! Translate between the single list of rows in the source and the
two groups used for the compressed matrix. -/
noncomputable section
namespace Candidate
open Finset MvPolynomial
open scoped Classical ComplexConjugate
variable {R Q : Type} [Fintype R] [DecidableEq R]
variable (I : Finset R)

theorem unpair_cost (s L : ℕ) :
    Set.MapsTo (fun x : ArrayOn R Q => x ∘ (pairLabels I).symm)
      (closure {y | Arithmetic s L y}) (closure (sums ↥I ↥Iᶜ Q s L)) := by
  apply Set.MapsTo.closure
  · intro x hx
    obtain ⟨ι,fi,p,hl,hp,E⟩ := hx
    refine ⟨ι,fi,fun i => rename ((pairRows I).symm.prodCongr (Equiv.refl Q)) (p i),hl,
      fun i => costs_rename _ (hp i),?_⟩
    rintro ⟨a,b⟩
    simp only [table,measured_reindex,reindex,Function.comp_apply,E]
    apply sum_congr rfl
    intro i _
    congr 1
    funext j
    change mergeRows I a b j = Sum.elim a b ((pairRows I).symm j)
    by_cases h : j ∈ I <;> simp [mergeRows,pairRows,h]
  · exact continuous_pi fun _ => continuous_apply _

theorem pair_iff {s L : ℕ} (x : ArrayOn R Q) :
    (x ∘ (pairLabels I).symm) ∈ closure (sums ↥I ↥Iᶜ Q s L) ↔
      x ∈ closure {y | Arithmetic s L y} := by
  refine ⟨fun h => ?_,fun h => unpair_cost I s L h⟩
  have E := pair_cost I s L h
  simpa only [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] using E

variable [Fintype Q] [DecidableEq Q] {r : ℕ}

theorem HalfCode.adjoint_raw (C : HalfCode R Q r) {T : Finset R}
    (dis : Disjoint I T) (sz : I.card + T.card = r)
    (x : ArrayOn R Q) (a b : I → Q) :
    (C.cut dis sz).raw (x ∘ (pairLabels I).symm) (a,b) =
      ∑ y : ↥Iᶜ → Q, conj (codeArray C (mergeRows I b y)) * x (mergeRows I a y) := by
  let D := C.cut dis sz
  let f := fun y => x (mergeRows I a y)
  let e := fun c => Cut.eye (I → Q) (b,c)
  have E : D.up e = fun y => codeArray C (mergeRows I b y) := by
    funext y
    have H := C.contract_eye I (mergeRows I b y)
    rw [merge_left,merge_right,C.contract_eq dis sz] at H
    exact H
  have H := D.adjoint e f
  rw [E] at H
  have Dg : cross e (D.down f) = D.down f b := by
    simp [cross,e,Cut.eye,apply_ite (starRingEnd ℂ),ite_mul]
  rw [Dg] at H
  exact H.symm

end Candidate
