import PairBit

/-! Generating the coefficient space and testing a trial factorization
at every coefficient, including those above the candidate degree. -/
namespace Hazard.Machine
open Cell Build Build.BinaryField
variable {I J : Type} {t : Task I} {s : Task J} {d n : I → ℕ}
    {x y : ∀ i, BinaryField.Word (d i)}

theorem Runs.getD {A : I → Type} {e : ∀ i, A i → Cell}
    {z : ∀ i, Option (A i)} {a : ∀ i, A i} (h : Runs t (fun i => optional (e i) (z i)))
    (f : Runs t (fun i => e i (a i))) : Runs t (fun i => e i ((z i).getD (a i))) :=
  (Runs.cond h.isSome h.fst f).cast fun i => by cases z i <;> rfl

theorem Runs.any {A : I → Type} {xs : ∀ i, List (A i)} {e : ∀ i, A i → Cell}
    (p : ∀ i, A i → Bool) (h : Runs t (fun i => series (e i) (xs i)))
    (len : Fits t (fun i => (xs i).length))
    (each : ∀ {J : Type} {s : Task J} (a : Access s t) (x : ∀ j, A (a j)),
      (∀ j, x j ∈ xs (a j)) → Runs s (fun j => e (a j) (x j)) →
      Runs s (fun j => Cell.flag (p (a j) (x j)))) :
    Runs t (fun i => Cell.flag ((xs i).any (p i))) := by
  apply (Runs.all (fun i x => !(p i x)) h len (fun a z u v => (each a z u v).neg)).neg.cast
  intro i
  induction xs i with
  | nil => rfl
  | cons x l ih =>
    simp only [List.all_cons,List.any_cons,Bool.not_and,Bool.not_not]
    cases p i x <;> simp [ih]

theorem Runs.lastBit (h : Runs t (fun i => bits (x i))) (l : Count t d) :
    Runs t (fun i => bitCell (x i (Fin.last (d i)))) :=
  h.atIndex (f:=fun i j => bitCell (x i j)) (j:=fun i => Fin.last (d i)) l

structure Space (t : Task I) (d : I → ℕ) : Prop where
  dim : Count t d
  size : Fits t (fun i => 2^(d i+1))

theorem Space.pull (h : Space t d) (a : Access s t) : Space s (fun j => d (a j)) :=
  ⟨h.dim.pull a,h.size.pull a⟩

theorem Space.len (h : Space t d) : Fits t (fun i => (BinaryField.list (d i)).length) :=
  h.size.mono (by simp [BinaryField.length])

theorem Space.words (h : Space t d) :
    Runs t (fun i => series bits (BinaryField.list (d i))) := by
  have H := Runs.vectors (ys:=fun _ => ([0,1] : List Bit)) (d:=fun _ => bitCell) (fun _ => 0)
    (.range h.dim.succ) (by simpa using h.dim.succ.bound) (Runs.literal _) (Fits.const 2)
    (by simp) (fun _ => List.nodup_finRange _) (by simpa using h.size)
  apply H.cast
  intro i
  unfold Machine.vectors BinaryField.list
  apply congrArg (fun e => series e _)
  funext f
  simp only [bits,vector,array,List.ofFn_eq_map,series]

theorem Space.zero (h : Space t d) :
    Runs t (fun i => bits (0 : BinaryField.Word (d i))) :=
  Runs.buildArray (fun i (j : Fin (d i+1)) => bitCell ((0 : BinaryField.Word (d i)) j))
    h.dim.succ (fun _ _ _ => Runs.literal (bitCell 0))

theorem Space.nonconstant (h : Space t d) (u : Runs t (fun i => bits (x i))) :
    Runs t (fun i => Cell.flag (BinaryField.nonconstant (x i))) := by
  unfold BinaryField.nonconstant
  apply Runs.any _ (Runs.range h.dim.succ) (by simpa using h.dim.succ.bound)
  intro J s a p _ w
  have P : Count s (fun j => (p j).val) :=
    ⟨w,(h.dim.succ.bound.pull a).mono fun _ => (p _).isLt.le⟩
  have R := (u.pull a).atIndex (f:=fun j k => bitCell (x (a j) k)) (j:=p) P
  exact ((Count.const 0).lt P).and (q:=fun j => decide (x (a j) (p j) ≠ 0)) R |>.cast
    (fun _ => by simp)

theorem Space.product {w : ∀ i, BinaryField.Word (d i)} (h : Space t d)
    (z : Runs t (fun i => bits (w i))) (u : Runs t (fun i => bits (x i)))
    (v : Runs t (fun i => bits (y i))) :
    Runs t (fun i => Cell.flag (matchesProduct (w i) (x i) (y i))) := by
  unfold matchesProduct
  apply Runs.allFin _ ((Count.const 2).times h.dim).succ
  intro J s a j r
  exact Checks.bit (t:=s) (.refl s) (fun k => bit (w (a k)) (j k).val)
    (fun k => prodBit (x (a k)) (y (a k)) (j k).val)
    ((z.pull a).bitRead r) ((u.pull a).bitProduct (v.pull a) r)

#print axioms Space.product

end Hazard.Machine
