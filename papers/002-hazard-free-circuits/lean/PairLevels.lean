import PairRow

/-! Running the complete sequence of levels, including the empty
table at depth zero and the final lookup of the root. -/
namespace Hazard.Machine
open Cell Build Emit Build.Direct

variable {I : Type} {t : Task I} {A : I → Type} {e : ∀ i, A i → Cell} {n : I → ℕ}
    {xs : ∀ i, List (A i)} {act : ∀ i, Direct.Action (A i) (Fin (n i))}

def Layer (t : Task I) (e : ∀ i, A i → Cell) (act : ∀ i, Direct.Action (A i) (Fin (n i))) :=
  ∀ {J : Type} {s : Task J} (a : Access s t) (f : ∀ j, A (a j) → Write (n (a j))),
    Family s (fun j => e (a j)) f →
    Family s (fun j => e (a j)) (fun j x => act (a j) x (f j))

variable [∀ i, DecidableEq (A i)]

theorem Layer.grow (h : Layer t e act) (c : Checks t e) (i : I) (l : Slots (A i)) (x : A i) :
    Rising (act i x (Direct.saved l)) := by
  let a := atPoint t i
  have P := Family.saved (l:=fun _ => l) (n:=fun _ => n i) (c.pull a)
    (Runs.literal (t:=point t i) (slots (e i) l)) (Fits.const _)
  exact (h a _ P).grow () x

theorem level_grow {m : ℕ} {T : Type} [DecidableEq T] (f : Direct.Action T (Fin m))
    (h : ∀ l x, Rising (f x (Direct.saved l))) (l : List T) (s : Bank m) :
    Monotone (fun k => (buffers l f k s).1.length) := by
  apply monotone_nat_of_le_succ
  intro k
  exact row_le _ (h (buffers l f k s).2) (buffers l f k s).1 (show [] <:+ l from List.nil_suffix)

theorem level_size {m : ℕ} {T : Type} [DecidableEq T] (f : Direct.Action T (Fin m))
    (l : List T) (s : Bank m) (k : ℕ) : (buffers l f k s).2.length ≤ l.length := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ k => exact (row_size _ _ _).le

theorem saved_grow {T : Type} [DecidableEq T] (l : Slots T) (x : T) {m : ℕ} :
    Rising (m:=m) (Direct.saved l x) := by
  rw [locate_eq]
  cases locate x l with
  | none => exact fun _ => Nat.le_succ _
  | some _ => exact fun _ => le_rfl

theorem Layer.root {d : I → ℕ} {x : ∀ i, A i} (h : Layer t e act) (c : Checks t e)
    (v : Runs t (fun i => series (e i) (xs i))) (len : Fits t (fun i => (xs i).length))
    (b : Count t d) (u : Runs t (fun i => e i (x i))) :
    Writes t (fun i => readRoot (xs i) (act i) (d i) (x i)) := by
  constructor
  · intro i s
    have H := level_grow (act i) (h.grow c i) (xs i) s (Nat.zero_le (d i))
    exact H.trans (saved_grow _ _ _)
  intro J r a s w B
  let z (j : J) (k : ℕ) := buffers (xs (a j)) (act (a j)) k (s j)
  let val (j : J) (k : ℕ) := result (slots (e (a j))) (z j k)
  have L (j : J) (k : ℕ) : (z j k).2.length ≤ (xs (a j)).length := level_size ..
  have R : Runs r (fun j => val j (d (a j))) := by
    apply Runs.repeat _ val (b.read.pull a) (b.bound.pull a) (w.both Runs.empty)
    intro K q y k le _ p
    let l (i : K) := (z (y i) (k i)).2
    let g := a.comp y
    have F := Family.saved (n:=fun i => n (g i)) (l:=l) (c.pull g) p.snd
      ((len.pull g).mono (fun i => L _ _))
    apply (h g _ F).row (v.pull g) (len.pull g) (fun i => (z (y i) (k i)).1) p.fst
    apply (B.pull y).mono
    intro i
    have G := level_grow (act (g i)) (h.grow c (g i)) (xs (g i)) (s (y i)) (le i)
    exact G.trans (saved_grow _ _ _)
  let last (j) := z j (d (a j))
  exact (Writes.saved (n:=fun j => n (a j)) (l:=fun j => (last j).2) (x:=fun j => x (a j))
    (c.pull a) R.snd ((len.pull a).mono fun _ => L _ _) (u.pull a)).here
    (s:=fun j => (last j).1) R.fst B

#print axioms Layer.root

end Hazard.Machine
