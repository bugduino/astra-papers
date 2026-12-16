import PairEquality

/-! Address lookup in the preceding table. A missing key emits a
constant. Duplicate keys select the first address. -/
namespace Hazard.Machine
open Cell Build Emit Build.Direct

def slots {A : Type} (e : A → Cell) := series (prod e num)

def locate {A : Type} [DecidableEq A] (x : A) : Slots A → Option ℕ
  | [] => none
  | (y,k)::l => if x = y then some k else locate x l

theorem locate_eq {A : Type} [DecidableEq A] (x : A) (l : Slots A) {m : ℕ} :
    (saved l x : Write m) = (match locate x l with
      | none => Direct.constant false
      | some i => Direct.use i) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨y,k⟩ := p
    rw [saved,locate]
    by_cases h : x = y <;> simp only [h,if_true,if_false,ih]

variable {I : Type} {t : Task I} {A : I → Type} {e : ∀ i, A i → Cell}
    {n : I → ℕ} {l : ∀ i, Slots (A i)} {x : ∀ i, A i} [∀ i, DecidableEq (A i)]

theorem Runs.locate (c : Checks t e) (h : Runs t (fun i => slots (e i) (l i)))
    (len : Fits t (fun i => (l i).length)) (u : Runs t (fun i => e i (x i))) :
    Runs t (fun i => optional num (Machine.locate (x i) (l i))) := by
  apply Runs.back (xs:=l) (e:=fun i => prod (e i) num)
    (fun i v => optional num (Machine.locate (x i) v)) h len Runs.empty
  intro J s a p r _ v w
  have E := c a (fun j => x (a j)) (fun j => (p j).1) (u.pull a) v.fst
  apply (Runs.cond E (v.snd.both Runs.empty) w).cast
  intro j
  simp only [Machine.locate,decide_eq_true_eq]
  split <;> rfl

theorem Writes.saved (c : Checks t e) (h : Runs t (fun i => slots (e i) (l i)))
    (len : Fits t (fun i => (l i).length)) (u : Runs t (fun i => e i (x i))) :
    Writes (n:=n) t (fun i => Direct.saved (l i) (x i)) := by
  apply Writes.option (y:=fun i => locate (x i) (l i)) (e:=fun _ => num)
    (Runs.locate (l:=l) (x:=x) c h len u)
  · intro J s a v E w
    exact (Writes.use (n:=fun j => n (a j)) (d:=v) w).cast fun j => by
      rw [locate_eq,E]
  · intro J s a E
    exact (Writes.constant (n:=fun j => n (a j))
      (Runs.literal (Cell.flag false))).cast fun j => by rw [locate_eq,E]

#print axioms Writes.saved

end Hazard.Machine
