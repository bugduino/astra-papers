import GateSeries

/-! Compile each of the three gate templates and the terminal rows
by direct register operations on the four coordinates of a name. -/
namespace Study003.Stacks.Layout.Gate
open Fast Compiler
variable {A : Type} [Size A] [Wire A] {z b i j : A → ℕ} {a : A → Bool}

def dummy : Line := .one ⟨control,true⟩
def view (k : ℕ) (u : Line) := (u.atoms.length,(pick u k).var,(pick u k).positive)
abbrev Lines (xs : A → List Line) := ∀ k, Series dummy (view k) xs
abbrev Codes (xs : A → List Code) := Series blank id xs

theorem initKey : Fast (fun _ : Unit => control) :=
  zero.pair (zero.pair (zero.pair zero))

theorem initCode : Fast (fun _ : Unit => id blank) :=
  zero.pair ((flag false).pair (zero.pair zero))

theorem initLine (k : ℕ) : Fast (fun _ : Unit => view k dummy) := by
  cases k <;> exact (lit 1).pair (initKey.pair (flag true))

theorem fast_pin (hz : Fast z) (hb : Fast b) (hi : Fast i) :
    Fast (fun x => pin (z x) (b x) (i x)) := by
  have p := hz.pair ((const zero).pair ((hi.minus hb).pair (const zero)))
  have q := hz.pair ((const (lit 1)).pair (((hb.trans dec).minus hi).pair (const zero)))
  exact ((hb.le hi).cond p q).cast fun x => by simp [pin]

abbrev Literal (u : A → Link.Atom Key) := Fast (fun x => ((u x).var,(u x).positive))

variable {u v w : A → Link.Atom Key} {r : A → Key} {xs : A → List Line}

theorem plus (h : Fast r) : Literal (fun x => pos (r x)) := h.pair (const (flag true))
theorem minus (h : Fast r) : Literal (fun x => neg (r x)) := h.pair (const (flag false))
theorem stop : Lines (fun _ : A => []) := fun k => Series.nil (initLine k)

theorem one (h : Literal u) (s : Lines xs) :
    Lines (fun x => .one (u x) :: xs x) := by
  intro k
  apply Series.cons _ (s k)
  cases k <;> exact (const (lit 1)).pair h

theorem two (h : Literal u) (g : Literal v) (s : Lines xs) :
    Lines (fun x => .two (u x) (v x) :: xs x) := by
  intro k
  apply Series.cons _ (s k)
  rcases k with _|_|k
  · exact (const (lit 2)).pair h
  · exact (const (lit 2)).pair g
  · exact (const (lit 2)).pair h

theorem triple (h : Literal u) (g : Literal v) (l : Literal w) (k : ℕ) :
    Fast (fun x => view k (.three (u x) (v x) (w x))) := by
  rcases k with _|_|_|k
  · exact (const (lit 3)).pair h
  · exact (const (lit 3)).pair g
  · exact (const (lit 3)).pair l
  · exact (const (lit 3)).pair h

theorem three (h : Literal u) (g : Literal v) (l : Literal w) (s : Lines xs) :
    Lines (fun x => .three (u x) (v x) (w x) :: xs x) :=
  fun k => Series.cons (triple h g l k) (s k)

theorem fast_cells {c : A → Code} (hz : Fast z) (hb : Fast b) (hc : Fast c) :
    Lines (fun x => cells (z x) (b x) (c x)) := by
  have T := hc.trans first
  have X := fast_pin hz hb (((hc.trans second).trans second).trans first)
  have Y := fast_pin hz hb (((hc.trans second).trans second).trans second)
  have G (j : ℕ) : Fast (fun x => (z x,1,b x,j)) :=
    hz.pair ((const (lit 1)).pair (hb.pair (const (lit j))))
  have L : Literal (fun x => ⟨(z x,1,b x,0),(c x).2.1⟩) :=
    (G 0).pair ((hc.trans second).trans first)
  have C := one L stop
  have N := two (plus X) (plus (G 0)) stop
  have B := three (plus (G 1)) (plus (G 2)) (plus (G 5))
    (three (minus (G 5)) (plus (G 3)) (plus (G 4))
    (two (minus (G 0)) (plus (G 4))
    (three (minus X) (plus (G 3)) (plus (G 4))
    (three (minus Y) (plus (G 2)) (plus (G 4)) stop))))
  intro k
  apply (Series.cond (T.eq (const zero)) (C k)
    (Series.cond (T.eq (const (lit 1))) (N k) (B k))).cast
  intro x
  simp [cells]

theorem body {us : A → List Code} (z : ℕ) (h : Codes us) :
    Lines (fun x => bodyRows z 0 (us x)) := by
  have I : Fast (fun x : A × ℕ => 0+x.2) := (const zero).plus second
  have c : Fast (fun x : A × ℕ => (us x.1)[x.2]?.getD blank) := h.get
  intro k
  exact Series.collect (f:=fun a i => cells z (0+i) ((us a)[i]?.getD blank))
    h.len (initLine k) (fast_cells (const (lit z)) I c k)

theorem side {us : A → List Code} {n : A → ℕ} (z : ℕ) (s : Bool)
    (h : Codes us) (hn : Fast n) (hj : Fast j) :
    Lines (fun x => sideRows z s (n x) (us x) (j x)) := by
  have sig (b : Bool) : Literal (fun _ : A => ⟨control,b⟩) :=
    const (initKey.pair (flag b))
  have C := three (sig s) (minus (fast_pin (const (lit z)) h.len hj))
    (plus (const ((lit z).pair ((lit 2).pair (zero.pair zero))))) stop
  have N : Fast (fun x : A × ℕ => (z,0,x.2,0)) :=
    (const (lit z)).pair ((const zero).pair (second.pair (const zero)))
  have S : Fast (fun x : A × ℕ => (z,2,x.2+1,0)) :=
    (const (lit z)).pair ((const (lit 2)).pair ((second.trans inc).pair (const zero)))
  have U : Literal (fun _ : A × ℕ => ⟨control,!s⟩) := const (initKey.pair (flag (!s)))
  intro k
  exact ((body z h k).append (C k)).append
    (Series.table (f:=fun _ i =>
      .three ⟨control,!s⟩ (pos (z,0,i,0)) (pos (z,2,i+1,0))) hn (initLine k)
      (triple U (plus N) (plus S) k))

#print axioms side

end Study003.Stacks.Layout.Gate
