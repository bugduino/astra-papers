import PairMemo
import PairField

/-! Computing the Toeplitz compression. The diagonal is selected
by two unary counter operations. -/
namespace Hazard.Machine
open Cell Build Build.BinaryField Hash

variable {I : Type} {t : Task I} {m a b : I → ℕ}

theorem Runs.bitVector (h : Count t m) (l : Fits t (fun i => 2^(m i))) :
    Runs t (fun i => series (vector bitCell) (Tables.words (m i))) := by
  have H := Runs.vectors (ys:=fun _ => ([0,1] : List Bit)) (d:=fun _ => bitCell) (fun _ => 0)
    (.range h) (by simpa using h.bound) (Runs.literal _) (Fits.const 2)
    (by simp) (fun _ => List.nodup_finRange _) (by simpa using l)
  apply H.cast
  intro i
  unfold Machine.vectors Tables.words
  apply congrArg (fun e => series e _)
  funext f
  simp only [vector,array,List.ofFn_eq_map,series]

theorem Runs.finBitSum (f : ∀ i, Fin (m i) → Bit) (h : Count t m)
    (each : ∀ {J : Type} {s : Task J} (a : Access s t) (j : ∀ y, Fin (m (a y))),
      Count s (fun y => (j y).val) → Runs s (fun i => bitCell (f (a i) (j i)))) :
    Runs t (fun i => bitCell (∑ j, f i j)) := by
  have H : Runs t (fun i => bitCell (((List.finRange (m i)).map (f i)).sum)) := by
    apply Runs.back (fun i l => bitCell ((l.map (f i)).sum)) (Runs.range h)
      (by simpa using h.bound) (Runs.literal (bitCell 0))
    intro J s a x p _ u v
    have l : Count s (fun j => (x j).val) :=
      ⟨u,(h.bound.pull a).mono fun _ => (x _).isLt.le⟩
    exact ((each a x l).bitAdd v).cast fun _ => by simp
  apply H.cast
  intro i
  rw [← List.sum_toFinset _ (List.nodup_finRange _)]
  rw [show (List.finRange (m i)).toFinset = Finset.univ by ext; simp]

theorem Runs.coordinate {A : I → Type} {e : ∀ i, A i → Cell}
    {x : ∀ i, Fin (m i) → A i}
    (h : Runs t (fun i => vector (e i) (x i))) (j : ∀ i, Fin (m i))
    (l : Count t (fun i => (j i).val)) : Runs t (fun i => e i (x i (j i))) :=
  h.atIndex (f:=fun i j => e i (x i j)) (j:=j) l

theorem Runs.toeplitz {z : ∀ i, Bits (a i + b i)} {x : ∀ i, Bits (a i+1)}
    (u : Count t a) (v : Count t b)
    (Z : Runs t (fun i => vector bitCell (z i))) (X : Runs t (fun i => vector bitCell (x i))) :
    Runs t (fun i => vector bitCell (Hash.toeplitz (a:=a i) (b:=b i) (z i) (x i))) := by
  apply Runs.buildArray (fun i j => bitCell (Hash.toeplitz (z i) (x i) j)) v
  intro J s y i R
  unfold Hash.toeplitz
  apply Runs.finBitSum _ (u.succ.pull y)
  intro K r w j S
  let d := y.comp w
  have T := (R.pull w).plus ((u.pull d).sub S)
  exact ((Z.pull d).coordinate (fun k => diagonal (i (w k)) (j k)) T).bitMul
    ((X.pull d).coordinate j S)

theorem Runs.present {A : I → Type} {e : ∀ i, A i → Cell} {l : ∀ i, List (A i)}
    (h : Runs t (fun i => series (e i) (l i))) (j : ∀ i, Fin (l i).length)
    (u : Count t (fun i => (j i).val)) : Runs t (fun i => e i ((l i).get (j i))) := by
  have V := Runs.get h u
  apply V.fst.cast
  intro i
  simp [List.getElem?_eq_getElem (j i).isLt,optional,left]

#print axioms Runs.toeplitz

end Hazard.Machine
