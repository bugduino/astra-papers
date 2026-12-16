import LayoutBatch

/-! Compile fixed link and literal templates by constructing each
row directly. Repeated vertices keep their order and multiplicity. -/
namespace Study003.Stacks.Layout
open Fast Graph Sheet
variable {A : Type} [Size A] [Wire A] {d : A → Address}

theorem cons_row {v : A → List Address} {rs : A → Rows Address}
    (h : Fast d) (f : Line v d) (g : Sheet rs d) :
    Sheet (fun x => v x :: rs x) d :=
  (single h f).append g

def rename {n : ℕ} (rs : Rows (Emit.Name (Fin n))) : Rows Address :=
  rs.map (List.map code)

variable {n : A → ℕ}
  {l m t : ∀ a, Graph.Ports (Emit.Name (Fin (n a)))}
  {r q : ∀ a, Emit.Name (Fin (n a))}

def PairFast (l : ∀ a, Graph.Ports (Emit.Name (Fin (n a)))) :=
  ∀ b, Fast (fun x => code (l x b))

theorem triple (hd : Fast d) (hl : PairFast l) (hm : PairFast m) (ht : PairFast t)
    (b : Bool) (z : ∀ a, Option (Emit.Name (Fin (n a))))
    (hz : Line (fun a => (z a).toList.map code) d) :
    Sheet (fun x => rename (triples (l x) (m x) (t x) b (z x))) d := by
  have H (i j : Bool) : Line (fun x =>
      (tripleRow (l x) (m x) (t x) b i j (z x)).map code) d :=
    Line.cons (hl i) (Line.cons (hm j) (Line.cons (ht (i ^^ j ^^ b)) hz))
  exact cons_row hd (H false false) (cons_row hd (H false true)
    (cons_row hd (H true false) (cons_row hd (H true true) (Sheet.nil hd))))

theorem direct_link (hd : Fast d) (hl : PairFast l) (hm : PairFast m) (ht : PairFast t) :
    Sheet (fun x => rename (links (l x) (m x) (t x) .D)) d :=
  triple hd hl hm ht true (fun _ => none) (Line.nil hd)

theorem left_link (hd : Fast d) (hl : PairFast l) (hm : PairFast m) (ht : PairFast t)
    (hr : Fast (fun x => code (r x))) :
    Sheet (fun x => rename (links (l x) (m x) (t x) (.L (r x)))) d :=
  triple hd hl hm ht true (fun x => some (r x)) (Line.cons hr (Line.nil hd))

theorem right_link (hd : Fast d) (hl : PairFast l) (hm : PairFast m) (ht : PairFast t)
    (hq : Fast (fun x => code (q x))) :
    Sheet (fun x => rename (links (l x) (m x) (t x) (.R (q x)))) d := by
  simp only [links,rename,List.map_append]
  exact (direct_link hd hl hm ht).append
    (triple hd hl hm ht false (fun x => some (q x)) (Line.cons hq (Line.nil hd)))

theorem chosenBit (ht : PairFast t) {f : A → Bool} (hf : Fast f) :
    Fast (fun x => code (t x (f x))) := by
  apply (hf.cond (ht true) (ht false)).cast
  intro x
  cases h : f x <;> rfl

theorem six (hd : Fast d) (hl : PairFast l) (ht : PairFast t)
    {f : A → Bool} (hf : Fast f) (hr : Fast (fun x => code (r x)))
    (hq : Fast (fun x => code (q x))) :
    Sheet (fun x => rename (sixRows (l x) (t x) (f x) (r x) (q x))) d := by
  have z := Line.nil hd
  have y := Line.cons hq z
  have u := Line.cons hr y
  have a := chosenBit ht hf
  have b := chosenBit ht hf.flip
  exact cons_row hd (Line.cons (hl true) y)
    (cons_row hd (Line.cons (hl true) (Line.cons a u))
    (cons_row hd (Line.cons (hl false) u)
    (cons_row hd (Line.cons (hl false) (Line.cons a y))
    (cons_row hd (Line.cons (hl false) (Line.cons b u))
    (cons_row hd (Line.cons (hl true) (Line.cons b u)) (Sheet.nil hd))))))

theorem appendRows {r s : ∀ a, Rows (Emit.Name (Fin (n a)))}
    (h : Sheet (fun a => rename (r a)) d) (j : Sheet (fun a => rename (s a)) d) :
    Sheet (fun a => rename (r a ++ s a)) d := by
  simp only [rename,List.map_append]
  exact h.append j

end Study003.Stacks.Layout
