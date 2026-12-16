import PairBranch

/-! A generator is run from its current list of numbered instructions.
Addresses are unary. Bounds on intermediate lists follow from the
length of the final list by monotonicity. -/
namespace Hazard.Machine
open Cell Build Emit Build.Direct

theorem Runs.length {I : Type} {t : Task I} {A : I → Type} {xs : ∀ i, List (A i)}
    {e : ∀ i, A i → Cell} (h : Runs t (fun i => series (e i) (xs i)))
    (b : Fits t (fun i => (xs i).length)) : Count t (fun i => (xs i).length) := by
  have H := Runs.fold (B:=fun _ => ℕ) xs e (fun _ => num) (fun _ => 0)
    (fun _ _ k => k+1) h b Runs.empty (fun _ _ _ _ _ u =>
      (Runs.empty.both u).cast (fun _ => (num_succ _).symm))
  refine ⟨H.cast (fun i => congrArg num ?_),b⟩
  induction xs i with
  | nil => rfl
  | cons x l ih => exact congrArg Nat.succ ih

def ins {n : ℕ} : Op (Fin n) → Cell
  | .con b => Cell.pair nil (Cell.pair nil (Cell.flag b))
  | .inp i => Cell.pair nil (Cell.pair (Cell.flag true) (num i.val))
  | .neg a => Cell.pair (Cell.flag true) (Cell.pair nil (num a))
  | .gate b p q => Cell.pair (Cell.flag true)
    (Cell.pair (Cell.flag true) (Cell.pair (Cell.flag b) (Cell.pair (num p) (num q))))

def tape {n : ℕ} (s : Mem (Fin n)) := series ins s

def result {n : ℕ} {T : Type} (e : T → Cell) (v : Mem (Fin n) × T) :=
  Cell.pair (tape v.1) (e v.2)

variable {I J : Type} {t : Task I} {r : Task J} {n : I → ℕ}
abbrev Bank (n : ℕ) := Mem (Fin n)
abbrev Write (n : ℕ) := Gen (Fin n)

/-- No property of the initial memory is assumed. The only other
information supplied to the program is the encoded environment. -/
structure Writes (t : Task I) (f : ∀ i, Write (n i)) : Prop where
  grows : ∀ i s, s.length ≤ (f i s).1.length
  execute : ∀ {J : Type} {r : Task J} (a : Access r t) (s : ∀ j, Bank (n (a j))),
    Runs r (fun j => tape (s j)) → Fits r (fun j => (f (a j) (s j)).1.length) →
    Runs r (fun j => result num (f (a j) (s j)))

variable {f g : ∀ i, Write (n i)} {b : I → Bool}

theorem Writes.pull (h : Writes t f) (a : Access r t) : Writes r (fun j => f (a j)) :=
  ⟨fun j => h.grows (a j),fun x => h.execute (a.comp x)⟩

theorem Writes.cast (h : Writes t f) (e : ∀ i, f i = g i) : Writes t g := funext e ▸ h

theorem Writes.use {d : I → ℕ} (h : Runs t (fun i => num (d i))) :
    Writes (n:=n) t (fun i => Direct.use (d i)) :=
  ⟨fun _ _ => le_rfl,fun a _ u _ => u.both (h.pull a)⟩

theorem Writes.constant (h : Runs t (fun i => Cell.flag (b i))) :
    Writes (n:=n) t (fun i => Direct.constant (b i)) := by
  refine ⟨fun _ _ => Nat.le_succ _,?_⟩
  intro J r a s v B
  have l := Runs.length (e:=fun _ => ins) (xs:=s) v (B.mono fun _ => Nat.le_succ _)
  exact ((Runs.empty.both (Runs.empty.both (h.pull a))).both v).both l.read

theorem Writes.input {p : ∀ i, Fin (n i)} (u : Runs t (fun i => num (p i).val))
    (h : Runs t (fun i => Cell.flag (b i))) : Writes t (fun i => Direct.input (p i) (b i)) := by
  have grow (i : I) (s : Bank (n i)) : s.length ≤ (Direct.input (p i) (b i) s).1.length := by
    unfold Direct.input
    split <;> simp
    omega
  refine ⟨grow,?_⟩
  intro J r a s v B
  have l := Runs.length (e:=fun _ => ins) (xs:=s) v (B.mono fun _ => grow _ _)
  have w := (Runs.empty.both ((Runs.literal (Cell.flag true)).both (u.pull a))).both v
  have z := ((Runs.literal (ins (n:=0) (.neg 0))).both w).both l.succ.read
  apply (Runs.cond (h.pull a) (w.both l.read) z).cast
  intro j
  cases e : b (a j) <;> simp only [Direct.input,e,if_true,Bool.false_eq_true,if_false] <;> rfl

theorem Runs.offset {s : ∀ i, Bank (n i)} {d : I → ℕ}
    (l : Count t (fun i => (s i).length)) (u : Runs t (fun i => num (d i))) :
    Runs t (fun i => num (dist (s i) (d i))) :=
  Runs.diff l ((Runs.empty.both u).cast (fun _ => (num_succ _).symm))

theorem Writes.binary (v : Runs t (fun i => Cell.flag (b i))) (h : Writes t f) (k : Writes t g) :
    Writes t (fun i => Direct.binary (b i) (f i) (g i)) := by
  refine ⟨fun i s => (h.grows i s).trans ((k.grows i _).trans (Nat.le_succ _)),?_⟩
  intro J r a s w B
  let z (j : J) := f (a j) (s j)
  let y (j : J) := g (a j) (z j).1
  have lim : Fits r (fun j => (y j).1.length) := B.mono (fun _ => Nat.le_succ _)
  have H := h.execute a s w (lim.mono fun _ => k.grows _ _)
  have K := k.execute a (fun j => (z j).1) H.fst lim
  have l := Runs.length (e:=fun _ => ins) (xs:=fun j => (y j).1) K.fst lim
  have x := Runs.offset (s:=fun j => (y j).1) (d:=fun j => (z j).2) l H.snd
  have q := Runs.offset (s:=fun j => (y j).1) (d:=fun j => (y j).2) l K.snd
  have one := Runs.literal (t:=r) (Cell.flag true)
  exact ((one.both (one.both ((v.pull a).both (x.both q)))).both K.fst).both l.read



def Access.refl (t : Task I) : Access t t := ⟨id,fun _ => rfl,Runs.input⟩

theorem Writes.here (h : Writes t f) {s : ∀ i, Bank (n i)}
    (v : Runs t (fun i => tape (s i))) (B : Fits t (fun i => (f i (s i)).1.length)) :
    Runs t (fun i => result num (f i (s i))) :=
  h.execute (.refl t) s v B

theorem Writes.branch (v : Runs t (fun i => Cell.flag (b i)))
    (y : ∀ {J : Type} {s : Task J} (a : Access s t), (∀ j, b (a j) = true) →
      Writes s (fun j => f (a j)))
    (no : ∀ {J : Type} {s : Task J} (a : Access s t), (∀ j, b (a j) = false) →
      Writes s (fun j => f (a j))) : Writes t f := by
  constructor
  · intro i l
    cases e : b i with
    | true => exact (y (narrow t (fun j => b j = true)) Subtype.property).grows ⟨i,e⟩ l
    | false => exact (no (narrow t (fun j => b j = false)) Subtype.property).grows ⟨i,e⟩ l
  · intro J r a l q B
    apply Runs.split (v.pull a)
    · let u := narrow r (fun j => b (a j) = true)
      exact (y (a.comp u) Subtype.property).execute (.refl _) (fun i => l (u i)) (q.pull u) (B.pull u)
    · let u := narrow r (fun j => b (a j) = false)
      exact (no (a.comp u) Subtype.property).execute (.refl _) (fun i => l (u i)) (q.pull u) (B.pull u)

#print axioms Writes.binary
#print axioms Writes.branch

end Hazard.Machine
