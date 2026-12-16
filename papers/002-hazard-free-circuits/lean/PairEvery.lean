import PairCurve

/-! Inspect a polynomial report at all occupied positions. Empty
positions require no coefficient values. -/
namespace Hazard.Machine
open Cell
variable {I : Type} {t : Task I} {A : I → Type} {e : ∀ i, A i → Cell}

theorem Runs.option {y : ∀ i, Option (A i)} {f : I → Cell}
    (h : Runs t (fun i => optional (e i) (y i)))
    (someCase : ∀ {J : Type} {s : Task J} (a : Access s t) (v : ∀ j, A (a j)),
      (∀ j, y (a j) = some (v j)) → Runs s (fun j => e (a j) (v j)) → Runs s (fun j => f (a j)))
    (noneCase : ∀ {J : Type} {s : Task J} (a : Access s t),
      (∀ j, y (a j) = none) → Runs s (fun j => f (a j))) : Runs t f := by
  apply Runs.casesOnBit h.isSome
  · intro J s a u
    let v (j : J) := (y (a j)).get (u j)
    have E (j : J) : y (a j) = some (v j) := (Option.some_get _).symm
    apply someCase a v E
    exact (h.pull a).fst.cast fun j => by rw [E]; rfl
  · intro J s a u
    apply noneCase a
    intro j
    have w := u j
    cases E : y (a j) <;> simp_all only [E,Option.isSome_some,Bool.true_eq_false]

end Hazard.Machine

namespace Hazard.Machine.Ink
open Cell Build BinaryField Recolor Packing Public
variable {I : Type} {t : Task I} {x : Access t compiler}
open Fast
variable {c : ∀ i, C (x i)} {m : ∀ i, Fin (x i).n}
    {y z : ∀ i, U (x i)} {r l : ∀ i, V (x i)} {w : ∀ i, K (x i)}

abbrev Poly (a : Case) := Coeffs (K a) a.width

theorem poly_program {p : ∀ i, Poly (x i)}
    (P : Runs t (fun i => vector elem (p i))) (W : Runs t (fun i => elem (w i))) :
    Runs t (fun i => elem (Fast.Menu.value (p i) (w i))) := by
  apply (dataField.pull x).sum (power_count.pull x)
  intro J s a j L
  have H := dataField.pull (x.comp a)
  exact H.mul (Runs.coordinate (x:=fun i => p (a i)) (e:=fun _ => elem) (P.pull a) j L)
    (H.pow (W.pull a) L)

theorem every (p : ∀ i, Fin (x i).width → Poly (x i) → Bool)
    (h : Runs t (fun i => second (x i) (r i)))
    (test : ∀ {J : Type} {s : Task J} (a : Access s t)
      (j : ∀ i, Fin (x (a i)).width) (u : ∀ i, Poly (x (a i))),
      Count s (fun i => (j i).val) → Runs s (fun i => vector elem (u i)) →
      Runs s (fun i => Cell.flag (p (a i) (j i) (u i)))) :
    Runs t (fun i => Cell.flag (Fast.Menu.every (r i) (p i))) := by
  have B := width_count.pull x
  apply Runs.all _ (Runs.range B) (by simpa using B.bound)
  intro J s a j _ W
  have L : Count s (fun i => (j i).val) :=
    ⟨W,(B.bound.pull a).mono fun _ => (j _).isLt.le⟩
  have H := Runs.coordinate (x:=fun i => r (a i)) (e:=fun _ => optional (vector elem))
    (h.pull a) j L
  apply Runs.option H
  · intro M q b u E k
    exact (test (a.comp b) (fun i => j (b i)) u (L.pull b) k).cast fun i => by dsimp only at E;rw [E];rfl
  · intro M q b E
    exact (Runs.literal (Cell.flag true)).cast fun i => by dsimp only at E;rw [E]

def check (a : Case) (c : C a) (m : Fin a.n) (y z : U a) (v : Bool) (r : V a) :=
  Fast.Menu.every r fun j p =>
    decide (Fast.Menu.value p (nodes a (some (v,j))) ≠ mark a c m y z (nodes a (some (v,j))))

theorem check_program (v : Bool)
    (H : Runs t (fun i => key (x i) (c i))) (M : Runs t (fun i => index (m i)))
    (Y : Runs t (fun i => first (x i) (y i))) (Z : Runs t (fun i => first (x i) (z i)))
    (R : Runs t (fun i => second (x i) (r i))) :
    Runs t (fun i => Cell.flag (check (x i) (c i) (m i) (y i) (z i) v (r i))) := by
  apply every (x:=x) (r:=r) _ R
  intro J s a j p L P
  let w (i : J) := nodes (x (a i)) (some (v,j i))
  have N := node_program (x:=x.comp a) (r:=fun i => some (v,j i)) (some_addr (x.comp a) v j L)
  have V := poly_program (x:=x.comp a) (p:=p) (w:=w) P N
  have B := marker (x:=x.comp a) (w:=w) (m:=fun i => m (a i)) (c:=fun i => c (a i))
    (y:=fun i => y (a i)) (z:=fun i => z (a i)) (H.pull a) (M.pull a) (Y.pull a) (Z.pull a) N
  exact (dataField.equal (x.comp a) _ _ V B).neg.cast fun _ => by simp [ne_eq,w];rfl

#print axioms check_program

end Hazard.Machine.Ink
