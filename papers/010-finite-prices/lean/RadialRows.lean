import Radial
import ListRank

namespace Astra.Isotropy
noncomputable section
open Classical Finset Module Submodule Finite
open scoped RealInnerProductSpace
variable {I : Type} [Fintype I] {U : Space I} {R h t : ℕ}

lemma extract (far : Apart U h) (dim : finrank ℝ U = R) (S : Finset I) (sm : S.card < h) :
    ∃ (f : Fin R → I) (b : Basis (Fin R) ℝ (Dual ℝ U)), Function.Injective f ∧
      (∀ j, f j ∉ S) ∧ ∀ j, b j = coord U (f j) := by
  let v (i : {i : I // i ∉ S}) := coord U i
  have full : span ℝ (Set.range v) = ⊤ := by
    by_contra he
    have low : finrank ℝ (span ℝ (Set.range v)) < finrank ℝ U := by
      rw [← Subspace.dual_finrank_eq]
      exact lt_of_le_of_ne (finrank_le _) (fun e => he (eq_top_of_finrank_eq e))
    obtain ⟨x,hx,nx,hh⟩ := escape _ low
    have le : (univ.filter fun i => x i ≠ 0) ⊆ S := by
      intro i hi
      by_contra hn
      exact (mem_filter.mp hi).2 (hh i (subset_span ⟨⟨i,hn⟩,rfl⟩))
    exact (not_lt_of_ge ((far x hx nx).trans (card_le_card le))) sm
  obtain ⟨κ,p,hp,hsp,hli⟩ := exists_linearIndependent' ℝ v
  letI : Fintype κ := Fintype.ofInjective p hp
  let b := Basis.mk hli ((hsp.trans full).ge)
  let e : κ ≃ Fin R := Fintype.equivOfCardEq
    (by rw [Fintype.card_fin,← dim,← Subspace.dual_finrank_eq]; exact (finrank_eq_card_basis b).symm)
  refine ⟨fun i => (p (e.symm i)).1,b.reindex e,
    Subtype.val_injective.comp (hp.comp e.symm.injective),fun j => (p _).2,?_⟩
  intro j
  rw [Basis.reindex_apply]; simp [b,v]

lemma disjoint_bases (far : Apart U h) (dim : finrank ℝ U = R) (rt : t*R < h) :
    ∃ (f : Fin t → Fin R → I) (b : Fin t → Basis (Fin R) ℝ (Dual ℝ U)),
      Function.Injective (Function.uncurry f) ∧ ∀ i j, b i j = coord U (f i j) := by
  induction t with
  | zero =>
    exact ⟨Fin.elim0,Fin.elim0,fun x => Fin.elim0 x.1,fun i => Fin.elim0 i⟩
  | succ t ih =>
    obtain ⟨f,b,hf,hb⟩ := ih (by rw [Nat.succ_mul] at rt; omega)
    let S := univ.image (Function.uncurry f)
    have sm : S.card < h := card_image_le.trans_lt (by
      simp only [card_univ,Fintype.card_prod,Fintype.card_fin]
      rw [Nat.succ_mul] at rt; omega)
    obtain ⟨g,c,hg,hs,hc⟩ := extract far dim S sm
    have ne (i j k) : g i ≠ f j k := by
      intro e
      exact hs i (e.symm ▸ (mem_image_of_mem (Function.uncurry f) (mem_univ (j,k))))
    refine ⟨Fin.cons g f,Fin.cons c b,?_,?_⟩
    · rintro ⟨i,j⟩ ⟨a,y⟩ he
      cases i using Fin.cases <;> cases a using Fin.cases <;>
        simp only [Function.uncurry_apply_pair,Fin.cons_zero,Fin.cons_succ] at he
      · rw [hg he]
      · exact (ne _ _ _ he).elim
      · exact (ne _ _ _ he.symm).elim
      · have hh := hf (a₁:=(_,j)) (a₂:=(_,y)) he
        cases hh
        rfl
    · intro i j
      cases i using Fin.cases <;> simp [hc,hb]
end
end Astra.Isotropy
