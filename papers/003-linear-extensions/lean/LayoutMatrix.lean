import LayoutSlots

/-! A sufficient interface for the final matrix pass. All five access
programs must themselves be compiled with polynomial stack bounds. -/
namespace Study003.Stacks.Layout
open Fast Stream.Matrix Graph
variable {A : Type} [Size A] [Wire A]
    {n : A → ℕ} {e : A → ℕ → ℕ → Bool} {x : A → ℕ → Bool}

theorem cross_fast (hn : Fast n) (he : Fast (fun z : (A × ℕ) × ℕ => e z.1.1 z.1.2 z.2)) :
    Fast (fun z : (A × ℕ) × ℕ => cross (n z.1.1) (e z.1.1) z.1.2 z.2) := by
  have a : Fast (fun z : (A × ℕ) × ℕ => z.1) := first
  have r := a.trans (first.trans hn)
  have i := a.trans second
  have j : Fast (fun z : (A × ℕ) × ℕ => z.2) := second
  exact ((i.lt r).both (r.le j)).both ((a.pair (j.minus r)).trans he)

theorem mark_fast (hn : Fast n) (hx : Fast (fun z : A × ℕ => x z.1 z.2)) :
    Fast (fun z : A × ℕ => marker (n z.1) (x z.1) z.2) := by
  have a : Fast (fun z : A × ℕ => z.1) := first
  have r := a.trans hn
  have i : Fast (fun z : A × ℕ => z.2) := second
  exact (r.le i).both ((a.pair (i.minus r)).trans hx)

variable {V : A → Type} [∀ a, DecidableEq (V a)]

structure Access (rs : ∀ a, Rows (V a)) (x y : ∀ a, V a) where
  hit : A → ℕ → ℕ → Bool
  l : A → ℕ → Bool
  r : A → ℕ → Bool
  rows : Fast (fun a => (rs a).length)
  names : Fast (fun a => (ids (rs a)).length)
  edges : Fast (fun z : (A × ℕ) × ℕ => hit z.1.1 z.1.2 z.2)
  fst : Fast (fun z : A × ℕ => l z.1 z.2)
  snd : Fast (fun z : A × ℕ => r z.1 z.2)
  edge : ∀ a (i : Fin (rs a).length) (j : Fin (ids (rs a)).length),
    hit a i.val j.val = decide ((ids (rs a)).get j ∈ (rs a).get i)
  left : ∀ a (i : Fin (ids (rs a)).length), l a i.val = decide ((ids (rs a)).get i = x a)
  right : ∀ a (i : Fin (ids (rs a)).length), r a i.val = decide ((ids (rs a)).get i = y a)

theorem fast_matrix {rs : ∀ a, Rows (V a)} {x y : ∀ a, V a} (a : Access rs x y) :
    Fast (fun i => fast (rs i) (x i) (y i)) := by
  have E := cross_fast (e:=a.hit) a.rows a.edges
  have X := mark_fast (x:=a.l) a.rows a.fst
  have Y := mark_fast (x:=a.r) a.rows a.snd
  have H := encode (e:=fun i => cross (rs i).length (a.hit i))
    (x:=fun i => marker (rs i).length (a.l i))
    (y:=fun i => marker (rs i).length (a.r i))
    (a.rows.plus a.names) E X Y
  apply H.cast
  intro i
  rw [fast_eq,matrix,data_eq _ (x i) (y i) _ _ _ (a.edge i) (a.left i) (a.right i)]

theorem writes_matrix {V : Bits → Type} [∀ a, DecidableEq (V a)]
    {rs : ∀ a, Rows (V a)} {x y : ∀ a, V a} (a : Access rs x y) :
    Feed.Writes (fun i => fast (rs i) (x i) (y i)) :=
  Feed.writer (fast_matrix a)

open Stream Tape

/-- This type isolates the access programs needed before matrix emission.
GateStep.writers composes these programs for arbitrary sources. -/
abbrev Ready (p q : Program) :=
  Access (V:=fun i => Emit.Name (Fin (Dense.instanceOf p q i).size))
    (fun i => (Dense.instanceOf p q i).output.rows)
    (fun i => (Dense.instanceOf p q i).output.first)
    (fun i => (Dense.instanceOf p q i).output.second)

theorem final_pass {p q : Program} (h : Ready p q) :
    Feed.Writes (Stream.Matrix.build p q) := writes_matrix h

#print axioms final_pass

end Study003.Stacks.Layout
