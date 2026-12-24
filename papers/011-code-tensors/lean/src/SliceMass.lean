import Operator
import Selection

noncomputable section
namespace Candidate.HalfCode
open Finset
open scoped Classical
variable {R Q : Type} [Fintype R] [DecidableEq R] [Fintype Q] [DecidableEq Q] {r : ℕ}
variable (C : HalfCode R Q r) {P K U : Finset R}

abbrev Pinned (P : Finset R) (a : P → Q) := {w : ↥C.words // C.read P w = a}

omit [Fintype Q] [DecidableEq Q] in
theorem pinned_inj (a : P → Q) (D : Finset R) (h : r ≤ (K ∪ U ∪ P ∪ D).card) :
    Function.Injective (fun w : C.Pinned P a => (C.read K w.val,C.read U w.val,C.read D w.val)) := by
  intro w v hw
  apply Subtype.ext
  apply C.determines h
  have E := Prod.mk.inj hw
  have F := Prod.mk.inj E.2
  funext i
  have H := i.property
  simp only [mem_union] at H
  rcases H with ((hk|hu)|hp)|hd
  · exact congrFun E.1 ⟨i.val,hk⟩
  · exact congrFun F.1 ⟨i.val,hu⟩
  · exact congrFun (w.property.trans v.property.symm) ⟨i.val,hp⟩
  · exact congrFun F.2 ⟨i.val,hd⟩

theorem side_mass (a : P → Q) (d : Disjoint K U) (d' : Disjoint (K ∪ U) P)
    (u : R → Q → ℂ) (unit : ∀ i ∈ U, mass (u i) = 1) (f : (K → Q) → ℂ) :
    ∑ w : C.Pinned P a, (‖f (C.read K w.val)‖ * block u U w.val.val)^2 ≤
      (Fintype.card Q : ℝ)^(r-(K.card+U.card+P.card)) * mass f := by
  let S := K ∪ U ∪ P
  have hc : S.card = K.card + U.card + P.card := by
    unfold S; rw [card_union_of_disjoint d',card_union_of_disjoint d]
  obtain ⟨D,hd,hs⟩ := exists_subset_card_eq (show r - S.card ≤ Sᶜ.card by
    rw [card_compl,C.size]
    omega)
  have he : r ≤ (K ∪ U ∪ P ∪ D).card := by
    have H : Disjoint S D := disjoint_left.mpr fun _ hi hj => mem_compl.mp (hd hj) hi
    rw [card_union_of_disjoint H]
    change r ≤ S.card + D.card
    omega
  let e := fun w : C.Pinned P a => (C.read K w.val,C.read U w.val,C.read D w.val)
  let v : U → Q → ℂ := fun i => u i.val
  let F := fun z : (K → Q) × (U → Q) × (D → Q) => ‖f z.1‖^2 * ‖pure v z.2.1‖^2
  have E (w : C.Pinned P a) : (‖f (C.read K w.val)‖ * block u U w.val.val)^2 = F (e w) := by
    change _ = ‖f (C.read K w.val)‖^2 * ‖pure v (C.read U w.val)‖^2
    rw [mul_pow,pure,norm_prod,block,← prod_attach U]
    rfl
  simp_rw [E]
  have h : (∑ w, F (e w)) ≤ ∑ z, F z := by
    rw [← sum_image (C.pinned_inj a D he).injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ =>
      mul_nonneg (sq_nonneg _) (sq_nonneg _))
  apply h.trans
  have V : ∑ b, ‖pure v b‖^2 = 1 := by
    rw [← mass,pure_mass]
    exact prod_eq_one fun i _ => unit i.val i.property
  rw [Fintype.sum_prod_type]
  simp only [F,Fintype.sum_prod_type,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,
    Fintype.card_coe,Nat.cast_pow,← mul_sum,V,mul_one,hs,hc]
  rw [← sum_mul, mul_comm, mass]
end Candidate.HalfCode
