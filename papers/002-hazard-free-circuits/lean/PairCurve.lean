import PairNodes

/-! Interpolation at any candidate parameter, using the old point
and both public announcements. -/
namespace Hazard.Machine.Ink
open Cell Build BinaryField Recolor Packing Public
variable {I : Type} {t : Task I} {x : Access t compiler}
open Fast
variable {c : ∀ i, C (x i)} {m : ∀ i, Fin (x i).n}
    {y z : ∀ i, U (x i)} {r l : ∀ i, V (x i)} {w : ∀ i, K (x i)}

def path (a : Case) (c : C a) (y z : U a) :=
  curveValue (nodes a) (points c.1 y z)

theorem interpolate {d : ∀ i, D (x i)}
    (H : Runs t (fun i => key (x i) (c i)))
    (Y : Runs t (fun i => first (x i) (y i))) (Z : Runs t (fun i => first (x i) (z i)))
    (W : Runs t (fun i => elem (w i))) (L : Count t (fun i => (d i).val)) :
    Runs t (fun i => elem (path (x i) (c i) (y i) (z i) (w i) (d i))) := by
  let val (i : I) := points (c i).1 (y i) (z i)
  have D0 := dataField.pull x
  have B := basis_program (x:=x) (w:=w) (r:=fun _ => none) (none_addr x) W
  have G := Runs.coordinate (e:=fun _ => elem) (x:=fun i => (c i).1) H.fst d L
  have row (v : Bool) : Runs t (fun i => elem
      (∑ j, val i (some (v,j)) (d i) * basis (x i) (w i) (some (v,j)))) := by
    apply D0.sum (width_count.pull x)
    intro J s a j P
    have Q := basis_program (x:=x.comp a) (w:=fun i => w (a i))
      (r:=fun i => some (v,j i)) (some_addr (x.comp a) v j P) (W.pull a)
    let f (i : J) := val (a i) (some (v,j i))
    have R : Runs s (fun i => vector elem (f i)) := by
      cases v
      · exact Runs.coordinate (x:=fun i => z (a i)) (e:=fun _ => vector elem) (Z.pull a) j P
      · exact Runs.coordinate (x:=fun i => y (a i)) (e:=fun _ => vector elem) (Y.pull a) j P
    exact (D0.pull a).mul
      (Runs.coordinate (x:=f) (e:=fun _ => elem) R (fun i => d (a i)) (L.pull a)) Q
  apply (D0.add (D0.mul G B) (D0.add (row true) (row false))).cast
  intro i
  simp only [path,curveValue,basis_eq,Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool]
  rfl

theorem path_program (H : Runs t (fun i => key (x i) (c i)))
    (Y : Runs t (fun i => first (x i) (y i))) (Z : Runs t (fun i => first (x i) (z i)))
    (W : Runs t (fun i => elem (w i))) :
    Runs t (fun i => vector elem (path (x i) (c i) (y i) (z i) (w i))) := by
  apply Runs.buildArray _ (dim_count.pull x)
  intro J s a j L
  exact interpolate (x:=x.comp a) (c:=fun i => c (a i)) (y:=fun i => y (a i))
    (z:=fun i => z (a i)) (w:=fun i => w (a i)) (d:=j)
    (H.pull a) (Y.pull a) (Z.pull a) (W.pull a) L

def mark (a : Case) (c : C a) (m : Fin a.n) (y z : U a) (w : K a) :=
  Recolor.atPoint (name a m) (path a c y z w)

theorem marker (H : Runs t (fun i => key (x i) (c i))) (M : Runs t (fun i => index (m i)))
    (Y : Runs t (fun i => first (x i) (y i))) (Z : Runs t (fun i => first (x i) (z i)))
    (W : Runs t (fun i => elem (w i))) :
    Runs t (fun i => elem (mark (x i) (c i) (m i) (y i) (z i) (w i))) :=
  evaluate (x:=x) (i:=m) (z:=fun i => path (x i) (c i) (y i) (z i) (w i)) M
    (path_program (x:=x) (c:=c) (y:=y) (z:=z) (w:=w) H Y Z W)

#print axioms marker

end Hazard.Machine.Ink
