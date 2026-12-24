import Products
import Projector

noncomputable section
namespace Candidate
open MvPolynomial Finset
variable {R S Q : Type} [Fintype R] [Fintype S] [AddCommGroup Q]

def shiftVars (δ : R → Q) (p : R × Q) : R × Q := (p.1,p.2 - δ p.1)

omit [Fintype R] in
theorem shift_injective (δ : R → Q) : Function.Injective (shiftVars δ) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  simp only [shiftVars, Prod.mk.injEq] at h
  obtain ⟨rfl,h⟩ := h
  rw [sub_left_inj.mp h]

theorem translated_label (δ x : R → Q) :
    Finsupp.mapDomain (shiftVars δ) (label (x+δ)) = label x := by
  change Finsupp.mapDomain.addMonoidHom (shiftVars δ) (label (x+δ)) = _
  rw [label, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change Finsupp.mapDomain _ _ = _
  rw [Finsupp.mapDomain_single]
  simp [shiftVars]

theorem measured_shift (δ x : R → Q) (p : Poly (R × Q)) :
    measured (rename (shiftVars δ) p) x = measured p (x+δ) := by
  have hh := coeff_rename_mapDomain (shiftVars δ) (shift_injective δ) p (label (x+δ))
  rw [translated_label] at hh
  exact hh

def RowShift.transform (D : RowShift R Q) (p : Poly (R × Q)) :=
  rescale (fun i => D.scale i.1 i.2) (rename (shiftVars D.delta) p)

omit [Fintype R] in
theorem RowShift.cost {p : Poly (R × Q)} {s : ℕ} (D : RowShift R Q) (hp : Costs s p) :
    Costs s (D.transform p) := costs_rescale _ (costs_rename _ hp)

theorem RowShift.measure (D : RowShift R Q) (p : Poly (R × Q)) (x : R → Q) :
    measured (D.transform p) x = D.act (measured p) x := by
  rw [transform, measure_rescale, measured_shift]
  rfl

def RowShift.pad (S : Type) (D : RowShift R Q) : RowShift (S ⊕ R) Q where
  delta := Sum.elim (fun _ => 0) D.delta
  scale := Sum.elim (fun _ _ => 1) D.scale

def table (p : Poly ((S ⊕ R) × Q)) (x : (S → Q) × (R → Q)) : ℂ :=
  measured p (Sum.elim x.1 x.2)

theorem RowShift.measure_right (D : RowShift R Q) (p : Poly ((S ⊕ R) × Q))
    (a : S → Q) (b : R → Q) :
    table ((D.pad S).transform p) (a,b) = D.act (fun y => table p (a,y)) b := by
  have hd : Sum.elim a b + (D.pad S).delta = Sum.elim a (b+D.delta) := by
    funext i; cases i <;> simp [pad]
  unfold table
  rw [RowShift.measure, RowShift.act, hd, Fintype.prod_sum_type]
  simp [pad, RowShift.act]

end Candidate
