import PairWords

/-! Full search for a monic irreducible polynomial on the cell machine.
The degree and the coefficient bound are both computed internally. -/
namespace Hazard.Machine
open Cell Build Build.BinaryField
variable {I J : Type} {t : Task I} {s : Task J} {d n : I → ℕ}
    {x y : ∀ i, BinaryField.Word (d i)}

theorem Space.accept (h : Space t d) (w : Runs t (fun i => bits (x i))) :
    Runs t (fun i => Cell.flag (accepts (x i))) := by
  unfold accepts
  apply Runs.and (w.lastBit h.dim)
  apply Runs.all _ h.words h.len
  intro J s a u _ U
  have H := h.pull a
  apply Runs.all _ H.words H.len
  intro K r b v _ V
  have P := H.pull b
  exact (((H.nonconstant U).pull b |>.and (P.nonconstant V)).and
    (P.product (w.pull (a.comp b)) (U.pull b) V)).neg

theorem Space.search (h : Space t d) :
    Runs t (fun i => optional bits (BinaryField.search (d i))) :=
  Runs.find (fun _ => accepts) h.words h.len (fun a _ _ u => (h.pull a).accept u)

structure FieldData (t : Task I) (m : I → Modulus) : Prop where
  words : Space t (fun i => (m i).d)
  modulus : Runs t (fun i => bits (m i).f)

theorem FieldData.pull {m : I → Modulus} (h : FieldData t m) (a : Access s t) :
    FieldData s (fun j => m (a j)) := ⟨h.words.pull a,h.modulus.pull a⟩

theorem FieldData.construct (h : Count t n) (pos : ∀ i, 0 < n i) :
    FieldData t (fun i => Elem.modulus (n i)) := by
  let m (i : I) := Elem.modulus (n i)
  have S : Space t (fun i => (m i).d) := by
    refine ⟨(h.log pos).succ,(((Fits.const 2).times h.bound).times (.const 2)).mono ?_⟩
    intro i
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (interval (pos i)).2
  refine ⟨S,?_⟩
  apply S.search.fst.cast
  intro i
  have E : BinaryField.search (m i).d = some (m i).f := by
    unfold m Elem.modulus
    exact (Option.some_get _).symm
  rw [E]
  rfl

theorem Space.unit (h : Space t d) :
    Runs t (fun i => bits (BinaryField.unit (d i))) := by
  apply Runs.buildArray (fun i j => bitCell (BinaryField.unit (d i) j)) h.dim.succ
  intro J s a z r
  apply (Runs.cond (r.eq (Count.const 0)) (Runs.literal (bitCell 1))
    (Runs.literal (bitCell 0))).cast
  intro j
  simp only [BinaryField.unit,decide_eq_true_eq]
  split <;> rfl

#print axioms FieldData.construct

end Hazard.Machine
