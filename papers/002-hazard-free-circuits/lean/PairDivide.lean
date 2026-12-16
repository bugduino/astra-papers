import PairModulus

/-! Division by the selected modulus. Search the full quotient and
remainder space, even if a candidate fails an early test. -/
namespace Hazard.Machine
open Cell Build Build.BinaryField
variable {I J : Type} {t : Task I} {s : Task J} {d n : I → ℕ}
    {x y : ∀ i, BinaryField.Word (d i)}

variable {m : I → Modulus} {w : ∀ i, BinaryField.Word (d i)}

def Coefficients (t : Task I) (f : I → ℕ → Bit) :=
  ∀ ⦃J : Type⦄ ⦃s : Task J⦄ (a : Access s t) (v : J → ℕ),
    Count s v → Runs s (fun j => bitCell (f (a j) (v j)))

theorem Coefficients.pull {f : I → ℕ → Bit} (h : Coefficients t f) (a : Access s t) :
    Coefficients s (fun j => f (a j)) := fun ⦃_ _⦄ z => h (a.comp z)

theorem Runs.bitZero {f : I → Bit} (h : Runs t (fun i => bitCell (f i))) :
    Runs t (fun i => Cell.flag (decide (f i = 0))) :=
  (Runs.neg (b:=fun i => decide (f i ≠ 0)) h).cast (fun _ => by simp)

theorem Space.trial {f : I → ℕ → Bit} (h : Space t d) (r : Coefficients t f)
    (F : Runs t (fun i => bits (w i)))
    (X : Runs t (fun i => bits (x i))) (Y : Runs t (fun i => bits (y i))) :
    Runs t (fun i => Cell.flag (good (w i) (f i) (x i,y i))) := by
  unfold good
  apply Runs.and (X.lastBit h.dim).bitZero
  apply Runs.allFin _ ((Count.const 2).times h.dim).succ
  intro J s a p P
  have U := r a _ P
  have V := ((X.pull a).bitRead P).bitAdd ((F.pull a).bitProduct (Y.pull a) P)
  exact Checks.bit (t:=s) (.refl s) _ _ U V

theorem Space.reduce {f : I → ℕ → Bit} (h : Space t d) (r : Coefficients t f)
    (F : Runs t (fun i => bits (w i))) :
    Runs t (fun i => bits (BinaryField.select (w i) (f i))) := by
  let code (i : I) := prod (bits (d:=d i)) (bits (d:=d i))
  have H : Runs t (fun i => series (code i) (quotientPairs (d i))) :=
    Runs.cross (fun _ x y => Cell.pair (bits x) (bits y)) h.words h.len h.words h.len
      (fun _ _ _ _ _ u v => u.both v)
  have L : Fits t (fun i => (quotientPairs (d i)).length) :=
    (h.len.times h.len).mono fun _ => (List.length_product _ _).le
  have Z := Runs.find (fun i => good (w i) (f i)) H L (fun a z _ u =>
    (h.pull a).trial (x:=fun j => (z j).1) (y:=fun j => (z j).2) (r.pull a)
      (F.pull a) u.fst u.snd)
  exact (Runs.getD (a:=fun _ => (0,0)) Z (h.zero.both h.zero)).fst

theorem Space.times (h : Space t d) (F : Runs t (fun i => bits (w i)))
    (X : Runs t (fun i => bits (x i))) (Y : Runs t (fun i => bits (y i))) :
    Runs t (fun i => bits (BinaryField.times (w i) (x i) (y i))) :=
  h.reduce (f:=fun i => prodBit (x i) (y i))
    (fun ⦃_ _⦄ a _ v => (X.pull a).bitProduct (Y.pull a) v) F

theorem Space.plus (h : Space t d) (F : Runs t (fun i => bits (w i)))
    (X : Runs t (fun i => bits (x i))) (Y : Runs t (fun i => bits (y i))) :
    Runs t (fun i => bits (BinaryField.plus (w i) (x i) (y i))) :=
  h.reduce (f:=fun i j => bit (x i) j + bit (y i) j)
    (fun ⦃_ _⦄ a _ v => ((X.pull a).bitRead v).bitAdd ((Y.pull a).bitRead v)) F

theorem Space.inv (h : Space t d) (F : Runs t (fun i => bits (w i)))
    (X : Runs t (fun i => bits (x i))) :
    Runs t (fun i => bits (invert (w i) (x i))) := by
  have Q : Checks t (fun i => bits (d:=d i)) :=
    Checks.vector (e:=fun _ => bitCell) Checks.bit h.dim.succ
  have Z := Runs.find (fun i => isInverse (w i) (x i)) h.words h.len (fun a z _ V =>
    (V.lastBit (h.dim.pull a)).bitZero.and
      (Q a (fun j => BinaryField.times (w (a j)) (x (a j)) (z j)) (fun j => BinaryField.unit (d (a j)))
        ((h.pull a).times (F.pull a) (X.pull a) V) (h.unit.pull a)))
  exact Runs.getD (a:=fun _ => 0) Z h.zero

#print axioms Space.inv

end Hazard.Machine
