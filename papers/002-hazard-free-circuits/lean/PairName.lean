import PairMonomial
import PairSend

/-! The point evaluation sums only the monomials selected by the
index bits. Distinct indices of bits give distinct monomials. -/
namespace Hazard.Machine.Ink
open Cell Build BinaryField Recolor Packing Public
variable {I : Type} {t : Task I} {x : Access t compiler}

def countBits (a : Case) := 2^(a.width+1)
def expo (a : Case) := Naming.vectors (a.width+1) (dim a)

theorem bits_count : Count compiler countBits :=
  (Count.const 2).pow width_count.succ (fun _ => by decide)
    ((liftSmall (Costed.width_exp 1)).mono fun _ => by rw [one_mul];exact le_rfl)

theorem expo_program : Runs compiler (fun a => series (vector index) (expo a)) := by
  let L := width_count.succ.succ
  apply enumerate (A:=fun a => Fin (a.width+1+1)) (l:=fun a => List.finRange (a.width+1+1))
    (e:=fun _ => index) (fun _ => 0) dim_count (Runs.range L)
    (by simpa using L.bound) (fun _ => by simp)
  apply (liftSmall (Costed.width_exp 2)).mono
  intro i
  rw [List.length_finRange]
  exact (Naming.radix_spec (Nat.succ_pos _)).2.2

theorem symbolic {j : ∀ i, Fin (countBits (x i))} (P : Count t (fun i => (j i).val)) :
    Runs t (fun i => vector index (Naming.symbols (low (x i)) (j i))) := by
  let k (i : I) : Fin (expo (x i)).length :=
    ⟨(j i).val,by rw [expo,Naming.vec_size]; exact (j i).isLt.trans_le (low _)⟩
  exact Runs.present (expo_program.pull x) k P

def term (a : Case) (z : D a → K a) (j : Fin (countBits a)) :=
  ((word (dim a) (Naming.symbols (low a) j)).map z).prod

theorem sum_name (a : Case) (i : Fin a.n) (z : D a → K a) :
    Recolor.atPoint (name a i) z =
      ∑ j : Fin (countBits a), if i.val.testBit j.val then term a z j else 0 := by
  have inj : Function.Injective (fun j => word (dim a) (Naming.symbols (low a) j)) := by
    intro x y he
    exact (Naming.symbols _).injective (word_injective _ _ (congrArg exponents he))
  unfold Recolor.atPoint name Naming.assign Naming.digits
  rw [Finset.sum_image inj.injOn,Finset.sum_filter]
  rfl

theorem evaluate {i : ∀ j, Fin (x j).n} {z : ∀ j, D (x j) → K (x j)}
    (P : Runs t (fun j => index (i j))) (Z : Runs t (fun j => vector elem (z j))) :
    Runs t (fun j => elem (Recolor.atPoint (name (x j) (i j)) (z j))) := by
  simp only [sum_name]
  have N : Count t (fun j => (i j).val) :=
    ⟨P,(countN.bound.pull x).mono fun _ => (i _).isLt.le⟩
  apply (dataField.pull x).sum (bits_count.pull x)
  intro J s a j L
  have H := monomial (x:=x.comp a) (u:=fun k => Naming.symbols (low (x (a k))) (j k))
    (z:=fun k => z (a k)) (symbolic (x:=x.comp a) (j:=j) L) (Z.pull a)
  apply (Runs.cond ((N.pull a).test L) H (dataField.zero.pull (x.comp a))).cast
  intro k
  split <;> rfl

theorem color_program {c : ∀ j, C (x j)} {i : ∀ j, Fin (x j).n}
    (H : Runs t (fun j => key (x j) (c j))) (P : Runs t (fun j => index (i j))) :
    Runs t (fun j => shade ((protocol (x j)).color (c j) (i j))) :=
  apply_program (x:=x) (j:=fun j => (c j).2) (p:=fun j =>
    Recolor.atPoint (name (x j) (i j)) (c j).1) H.snd
    (evaluate (x:=x) (i:=i) (z:=fun j => (c j).1) P H.fst)

#print axioms color_program

end Hazard.Machine.Ink
