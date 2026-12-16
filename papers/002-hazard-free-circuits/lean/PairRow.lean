import PairSaved

/-! Generating one state table. Each item computation is a fixed
program which can consult a saved table but cannot call a Lean function
on a key. -/
namespace Hazard.Machine
open Cell Build Emit Build.Direct

variable {I : Type} {t : Task I} {A : I → Type} {e : ∀ i, A i → Cell} {n : I → ℕ}
    {xs : ∀ i, List (A i)} {f : ∀ i, A i → Write (n i)}

def Family (t : Task I) (e : ∀ i, A i → Cell) (f : ∀ i, A i → Write (n i)) :=
  ∀ ⦃J : Type⦄ ⦃s : Task J⦄ (a : Access s t) (x : ∀ j, A (a j)),
    Runs s (fun j => e (a j) (x j)) → Writes s (fun j => f (a j) (x j))

theorem Family.pull {J : Type} {s : Task J} (h : Family t e f) (a : Access s t) :
    Family s (fun j => e (a j)) (fun j => f (a j)) :=
  fun ⦃_ _⦄ x => h (a.comp x)

theorem Family.grow (h : Family t e f) (i : I) (x : A i) : Rising (f i x) :=
  (h (atPoint t i) (fun _ => x) (Runs.literal (t:=point t i) (e i x))).grows ()

theorem row_le {m : ℕ} {T : Type} (f : T → Write m) (h : ∀ x, Rising (f x))
    (s : Bank m) {p l : List T} (q : p <:+ l) : (row f p s).1.length ≤ (row f l s).1.length := by
  obtain ⟨xs,rfl⟩ := q
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => exact ih.trans (h x _)

theorem row_size {m : ℕ} {T : Type} (f : T → Write m) (s : Bank m) (l : List T) :
    (row f l s).2.length = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => exact congrArg Nat.succ ih

theorem Family.row (h : Family t e f) (v : Runs t (fun i => series (e i) (xs i)))
    (len : Fits t (fun i => (xs i).length)) (s : ∀ i, Bank (n i))
    (r : Runs t (fun i => tape (s i))) (B : Fits t (fun i => (Direct.row (f i) (xs i) (s i)).1.length)) :
    Runs t (fun i => result (slots (e i)) (Direct.row (f i) (xs i) (s i))) := by
  apply Runs.back (fun i l => result (slots (e i)) (Direct.row (f i) l (s i))) v len
    (r.both Runs.empty)
  intro J u a x p hp w y
  let z (j : J) := Direct.row (f (a j)) (p j) (s (a j))
  have V := (h a x w).here (s:=fun j => (z j).1) y.fst
    ((B.pull a).mono fun j => row_le _ (h.grow _) _ (hp j))
  exact V.fst.both ((w.both V.snd).both y.snd)

variable [∀ i, DecidableEq (A i)]

theorem Family.saved {l : ∀ i, Slots (A i)} (c : Checks t e)
    (h : Runs t (fun i => slots (e i) (l i))) (len : Fits t (fun i => (l i).length)) :
    Family (n:=n) t e (fun i => Direct.saved (l i)) :=
  fun ⦃_ _⦄ a x u => Writes.saved (l:=fun j => l (a j)) (x:=x) (c.pull a) (h.pull a) (len.pull a) u

#print axioms Family.row

end Hazard.Machine
