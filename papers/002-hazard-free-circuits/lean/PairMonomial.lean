import PairKit

/-! Products of field elements and the value of a monomial whose
multiplicities are given by a vector of small exponents. -/
namespace Hazard.Machine
open Cell Build BinaryField Recolor
variable {I : Type} {t : Task I} {l : I → ℕ}
variable {q : I → Modulus}

theorem FieldData.prod (h : FieldData t q) (L : Count t l) (f : ∀ i, Fin (l i) → Elem (q i))
    (each : ∀ {J : Type} {s : Task J} (a : Access s t) (j : ∀ i, Fin (l (a i))),
      Count s (fun i => (j i).val) → Runs s (fun i => elem (f (a i) (j i)))) :
    Runs t (fun i => elem (∏ j, f i j)) := by
  have H : Runs t (fun i => elem (((List.finRange (l i)).map (f i)).prod)) := by
    apply Runs.back (fun i r => elem ((r.map (f i)).prod)) (Runs.range L)
      (by simpa using L.bound) (h.one.cast fun _ => by simp)
    intro J s a x p _ u v
    have N : Count s (fun j => (x j).val) := ⟨u,(L.bound.pull a).mono fun _ => (x _).isLt.le⟩
    exact ((h.pull a).mul (each a x N) v).cast fun _ => by simp
  apply H.cast
  intro i
  rw [← List.prod_toFinset _ (List.nodup_finRange _)]
  rw [show (List.finRange (l i)).toFinset = Finset.univ by ext; simp]

theorem word_eval {K : Type} [CommMonoid K] {b r : ℕ} (u : Fin r → Fin (b+1))
    (z : Fin r → K) : ((word r u).map z).prod = ∏ j, z j^(u j).val := by
  induction r with
  | zero => simp [word]
  | succ r ih =>
    rw [word,List.map_append,List.map_replicate,List.prod_append,List.prod_replicate,
      List.map_map,Fin.prod_univ_succ]
    exact congrArg (_ * ·) (ih (fun j => u j.succ) (z ∘ Fin.succ))

end Hazard.Machine

namespace Hazard.Machine.Ink
open Cell Build BinaryField Recolor Packing Public
variable {I : Type} {t : Task I} {x : Access t compiler}

theorem monomial {u : ∀ i, D (x i) → Fin ((x i).width+1+1)}
    {z : ∀ i, D (x i) → K (x i)}
    (U : Runs t (fun i => vector index (u i))) (Z : Runs t (fun i => vector elem (z i))) :
    Runs t (fun i => elem (((word (dim (x i)) (u i)).map (z i)).prod)) := by
  simp only [word_eval]
  apply (dataField.pull x).prod (dim_count.pull x)
  intro J s a j P
  have C : Count s (fun i => (u (a i) (j i)).val) :=
    ⟨Runs.coordinate (x:=fun i => u (a i)) (e:=fun _ => index) (U.pull a) j P,
      (width_count.succ.bound.pull (x.comp a)).mono fun i => Nat.le_of_lt_succ (u _ _).isLt⟩
  have T := Runs.coordinate (x:=fun i => z (a i)) (e:=fun _ => elem) (Z.pull a) j P
  exact (dataField.pull (x.comp a)).pow T C

#print axioms monomial

end Hazard.Machine.Ink
