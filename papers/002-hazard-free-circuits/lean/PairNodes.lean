import PairName

/-! The two rows of interpolation slots and the distinguished node.
A slot is addressed by its index in the field enumeration. -/
namespace Hazard.Machine.Ink
open Cell Build BinaryField Recolor Packing Public
variable {I : Type} {t : Task I} {x : Access t compiler}
open Fast
abbrev S (a : Case) := Slot a.width

def addr (a : Case) (r : S a) := (Naming.node a.width r).val

theorem none_addr (x : Access t compiler) : Count t (fun i => addr (x i) none) := Count.const 0

theorem some_addr (x : Access t compiler) (v : Bool)
    (j : ∀ i, Fin (x i).width) (h : Count t (fun i => (j i).val)) :
    Count t (fun i => addr (x i) (some (v,j i))) := by
  cases v
  · exact h.succ
  · exact (h.plus (width_count.pull x)).succ

variable {r l : ∀ i, S (x i)}

theorem node_program (h : Count t (fun i => addr (x i) (r i))) :
    Runs t (fun i => elem (nodes (x i) (r i))) :=
  Runs.present (dataField.entries.pull x)
    (fun i => Fin.castLE (room (x i)) (Naming.node _ (r i))) h

theorem eq_addr (a : Case) (r l : S a) : addr a r = addr a l ↔ r = l :=
  ⟨fun h => Naming.node_inj _ (Fin.ext h),fun h => h ▸ rfl⟩

def factor (a : Case) (w : K a) (r l : S a) :=
  if l ≠ r then ((nodes a r - nodes a l)⁻¹ * (w - nodes a l)) else 1

variable {w : ∀ i, K (x i)}

theorem factor_program (h : Count t (fun i => addr (x i) (r i)))
    (d : Count t (fun i => addr (x i) (l i))) (p : Runs t (fun i => elem (w i))) :
    Runs t (fun i => elem (factor (x i) (w i) (r i) (l i))) := by
  have H := dataField.pull x
  have R := node_program (x:=x) (r:=r) h
  have L := node_program (x:=x) (r:=l) d
  have V := H.mul (H.inv (H.sub R L)) (H.sub p L)
  apply (Runs.cond (d.eq h) H.one V).cast
  intro i
  simp only [decide_eq_true_eq,eq_addr,factor,ne_eq]
  split <;> simp_all only [not_true_eq_false,not_false_eq_true,if_false,if_true]

def basis (a : Case) (w : K a) (r : S a) := ∏ l, factor a w r l

theorem basis_eq (a : Case) (w : K a) (r : S a) :
    (∏ i ∈ Finset.univ.erase r, ((nodes a r - nodes a i)⁻¹ * (w - nodes a i))) =
      basis a w r := by
  have h : Finset.univ.erase r = Finset.univ.filter (fun i => i ≠ r) := by ext;simp
  rw [h,Finset.prod_filter]
  rfl

theorem basis_program (h : Count t (fun i => addr (x i) (r i)))
    (p : Runs t (fun i => elem (w i))) :
    Runs t (fun i => elem (basis (x i) (w i) (r i))) := by
  have H := dataField.pull x
  have row (v : Bool) : Runs t (fun i => elem
      (∏ j, factor (x i) (w i) (r i) (some (v,j)))) := by
    apply H.prod (width_count.pull x)
    intro J s a j P
    exact factor_program (x:=x.comp a) (r:=fun i => r (a i)) (l:=fun i => some (v,j i))
      (h.pull a) (some_addr (x.comp a) v j P) (p.pull a)
  have Z := factor_program (x:=x) (r:=r) (l:=fun _ => none) h (none_addr _) p
  apply (H.mul Z (H.mul (row true) (row false))).cast
  intro i
  unfold basis
  rw [Fintype.prod_option,Fintype.prod_prod_type,Fintype.prod_bool]

#print axioms basis_program

end Hazard.Machine.Ink
