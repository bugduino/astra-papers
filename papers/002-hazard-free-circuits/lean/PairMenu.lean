import PairKeys

/-! The two rounds of recoloring messages. Each read of an answer
must be implemented by a uniform cell program. No menu primitive
occurs in the instruction set. -/
namespace Hazard.Machine
open Cell Build Emit Build.Direct Hazard.Fast Recolor

def shade (c : Color) :=
  Cell.pair (Cell.flag (decide (c = .U))) (Cell.flag (decide (c = .A)))

def answer {C : Type} (e : C → Cell) : Bool ⊕ C → Cell
  | .inl b => Cell.pair nil (Cell.flag b)
  | .inr c => Cell.pair (Cell.flag true) (e c)

variable {I J : Type} {t : Task I} {s : Task J} {n : I → ℕ} {C U V : I → Type}
    {e : ∀ i, C i → Cell} {u : ∀ i, U i → Cell} {v : ∀ i, V i → Cell}
    {p : ∀ i, Plan (Fin (n i)) (C i) (U i) (V i)}

structure Menu (t : Task I) (p : ∀ i, Plan (Fin (n i)) (C i) (U i) (V i))
    (e : ∀ i, C i → Cell) (u : ∀ i, U i → Cell) (v : ∀ i, V i → Cell) : Prop where
  start : Runs t (fun i => e i (p i).start)
  first : Runs t (fun i => series (u i) (p i).first)
  second : Runs t (fun i => series (v i) (p i).second)
  l : Fits t (fun i => (p i).first.length)
  r : Fits t (fun i => (p i).second.length)
  color : ∀ {J : Type} {s : Task J} (a : Access s t)
    (c : ∀ j, C (a j)) (pos : ∀ j, Fin (n (a j))),
    Runs s (fun j => e (a j) (c j)) → Runs s (fun j => index (pos j)) →
    Runs s (fun j => shade ((p (a j)).color (c j) (pos j)))
  resolve : ∀ {J : Type} {s : Task J} (a : Access s t)
    (c : ∀ j, C (a j)) (pos : ∀ j, Fin (n (a j))) (o : Color)
    (x y : ∀ j, U (a j)) (r w : ∀ j, V (a j)),
    Runs s (fun j => e (a j) (c j)) → Runs s (fun j => index (pos j)) →
    Runs s (fun j => u (a j) (x j)) → Runs s (fun j => u (a j) (y j)) →
    Runs s (fun j => v (a j) (r j)) → Runs s (fun j => v (a j) (w j)) →
    Runs s (fun j => answer (e (a j)) ((p (a j)).resolve (c j) (pos j) o (x j) (y j) (r j) (w j)))

theorem Menu.pull (h : Menu t p e u v) (a : Access s t) :
    Menu s (fun j => p (a j)) (fun j => e (a j)) (fun j => u (a j)) (fun j => v (a j)) :=
  ⟨h.start.pull a,h.first.pull a,h.second.pull a,h.l.pull a,h.r.pull a,
    fun z => h.color (a.comp z),fun z => h.resolve (a.comp z)⟩

theorem Writes.choose {f : ∀ i, C i → Write (n i)}
    {r : ∀ i, Bool ⊕ C i} (h : Family t e f)
    (z : Runs t (fun i => answer (e i) (r i))) : Writes t (fun i => Direct.choose (f i) (r i)) := by
  let tag (i : I) := (r i).isRight
  have E : Runs t (fun i => Cell.flag (tag i)) := z.fst.cast fun i => by
    unfold tag
    cases r i <;> rfl
  apply Writes.branch E
  · intro J s a w
    have H (j : J) : ∃ c, r (a j) = .inr c := by
      have W := w j
      unfold tag at W
      generalize r (a j) = z at W ⊢
      cases z <;> simp_all [Sum.isRight]
    choose c hc using H
    have V : Runs s (fun j => e (a j) (c j)) :=
      (z.pull a).snd.cast fun j => by rw [hc];rfl
    exact (h a c V).cast fun j => by rw [hc];rfl
  · intro J s a w
    have H (j : J) : ∃ b, r (a j) = .inl b := by
      have W := w j
      unfold tag at W
      generalize r (a j) = z at W ⊢
      cases z <;> simp_all [Sum.isRight]
    choose b hb using H
    have V : Runs s (fun j => Cell.flag (b j)) :=
      (z.pull a).snd.cast fun j => by rw [hb];rfl
    exact (Writes.constant (n:=fun j => n (a j)) V).cast fun j => by rw [hb];rfl

theorem Menu.move (h : Menu t p e u v) {f : ∀ i, C i → Write (n i)}
    {c : ∀ i, C i} {pos : ∀ i, Fin (n i)} (o : Color)
    (H : Family t e f) (w : Runs t (fun i => e i (c i))) (z : Runs t (fun i => index (pos i))) :
    Writes t (fun i => Direct.move (p i) (c i) (pos i) o (f i)) := by
  apply Writes.exchange h.first h.l
  intro J s a x y _ _ u v
  apply Writes.exchange (h.second.pull a) (h.r.pull a)
  intro K r b j k _ _ q d
  let g := a.comp b
  exact Writes.choose (H.pull g)
    (h.resolve g (fun i => c (g i)) (fun i => pos (g i)) o (fun i => x (b i)) (fun i => y (b i)) j k
      (w.pull g) (z.pull g) (u.pull b) (v.pull b) q d)

#print axioms Menu.move

end Hazard.Machine
