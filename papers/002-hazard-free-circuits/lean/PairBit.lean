import PairResult

/-! Binary coefficient vectors. Every coefficient lookup walks the
actual list. Out-of-range positions return zero. -/
namespace Hazard.Machine
open Cell Build Build.BinaryField
variable {I J : Type} {t : Task I} {s : Task J} {d n : I → ℕ}
    {x y : ∀ i, BinaryField.Word (d i)}

def bitCell (x : Bit) := Cell.flag (decide (x ≠ 0))
def bits {d : ℕ} (x : BinaryField.Word d) := vector bitCell x
variable {a b : I → Bit}

theorem bitEq (x y : Bit) : decide ((decide (x ≠ 0)) = decide (y ≠ 0)) = decide (x = y) :=
  (by decide : ∀ u v : Bit, decide ((decide (u ≠ 0)) = decide (v ≠ 0)) = decide (u = v)) x y

theorem Checks.bit : Checks t (fun _ => bitCell) := by
  intro J s _ x y u v
  exact (Runs.iff (p:=fun j => decide (x j ≠ 0)) (q:=fun j => decide (y j ≠ 0)) u v).cast
    (fun _ => congrArg Cell.flag (bitEq _ _))

theorem Runs.bitAdd (h : Runs t (fun i => bitCell (a i))) (g : Runs t (fun i => bitCell (b i))) :
    Runs t (fun i => bitCell (a i + b i)) := by
  have E : ∀ x y : Bit, (!decide ((decide (x ≠ 0)) = decide (y ≠ 0))) = decide (x+y ≠ 0) := by decide
  exact (Runs.iff (p:=fun i => decide (a i ≠ 0)) (q:=fun i => decide (b i ≠ 0)) h g).neg.cast
    (fun _ => congrArg Cell.flag (E _ _))

theorem Runs.bitMul (h : Runs t (fun i => bitCell (a i))) (g : Runs t (fun i => bitCell (b i))) :
    Runs t (fun i => bitCell (a i * b i)) := by
  have E : ∀ x y : Bit, (decide (x ≠ 0) && decide (y ≠ 0)) = decide (x*y ≠ 0) := by decide
  exact (Runs.and (p:=fun i => decide (a i ≠ 0)) (q:=fun i => decide (b i ≠ 0)) h g).cast
    (fun _ => congrArg Cell.flag (E _ _))

theorem Runs.bitRead (h : Runs t (fun i => bits (x i))) (v : Count t n) :
    Runs t (fun i => bitCell (bit (x i) (n i))) := by
  have H := h.slide v.read v.bound
  apply H.fst.cast
  intro i
  simp only [bits,vector,array,shift,bit]
  split
  next he =>
    rw [List.drop_eq_getElem_cons (by simpa using he)]
    simp only [line,List.foldr_cons,left,List.getElem_ofFn]
  next he =>
    rw [List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_gt he)]
    rfl

theorem Runs.allFin (p : ∀ i, Fin (n i) → Bool) (N : Count t n)
    (test : ∀ {J : Type} {s : Task J} (a : Access s t) (v : ∀ j, Fin (n (a j))),
      Count s (fun j => (v j).val) → Runs s (fun j => Cell.flag (p (a j) (v j)))) :
    Runs t (fun i => Cell.flag ((List.finRange (n i)).all (p i))) := by
  apply Runs.all _ (Runs.range N) (by simpa using N.bound)
  intro J s a v _ w
  exact test a v ⟨w,(N.bound.pull a).mono fun _ => (v _).isLt.le⟩

theorem Runs.naturals (h : Count t n) : Runs t (fun i => series num (List.range (n i))) :=
  (Runs.range h).cast fun i => by
    apply congrArg line
    apply List.ext_getElem <;> simp

theorem Runs.bitSum (f : I → ℕ → Bit) (h : Count t n)
    (each : ∀ {J : Type} {s : Task J} (a : Access s t) (j : J → ℕ),
      Count s j → Runs s (fun i => bitCell (f (a i) (j i)))) :
    Runs t (fun i => bitCell (∑ j ∈ Finset.range (n i), f i j)) := by
  have H : Runs t (fun i => bitCell (((List.range (n i)).map (f i)).sum)) := by
    apply Runs.back (fun i l => bitCell ((l.map (f i)).sum)) (Runs.naturals h)
      (by simpa using h.bound) (Runs.literal (bitCell 0))
    intro J s a x p hs u v
    have l : Count s x := ⟨u,(h.bound.pull a).mono fun j =>
      (List.mem_range.mp ((hs j).subset (by simp))).le⟩
    exact ((each a x l).bitAdd v).cast fun _ => by simp
  apply H.cast
  intro i
  rw [← List.sum_toFinset _ List.nodup_range]
  rw [show (List.range (n i)).toFinset = Finset.range (n i) by ext; simp]

theorem Runs.bitProduct (u : Runs t (fun i => bits (x i))) (v : Runs t (fun i => bits (y i)))
    (h : Count t n) : Runs t (fun i => bitCell (prodBit (x i) (y i) (n i))) := by
  have H := Runs.bitSum (fun i j => bit (x i) j * bit (y i) (n i-j)) h.succ
    (fun a _ q => ((u.pull a).bitRead q).bitMul ((v.pull a).bitRead ((h.pull a).sub q)))
  exact H.cast fun i => by
    rw [prodBit,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j k => bit (x i) j * bit (y i) k)]

#print axioms Runs.bitProduct

end Hazard.Machine
