import PairEvery

/-! Test proposed parameter and color map pairs in the same order as
the public plan, stopping semantically at the first fitting pair. -/
namespace Hazard.Machine.Ink
open Cell Build BinaryField Recolor Packing Public
variable {I : Type} {t : Task I} {x : Access t compiler}
open Fast
variable {c : ∀ i, C (x i)} {m : ∀ i, Fin (x i).n}
    {y z : ∀ i, U (x i)} {r l : ∀ i, V (x i)} {w : ∀ i, K (x i)}

abbrev Trial (a : Case) := K a × Idx a
def ticket (a : Case) : Trial a → Cell := prod elem index
def order (a : Case) := letters a ×ˢ List.finRange (palette a).length

theorem order_program : Runs compiler (fun a => series (ticket a) (order a)) :=
  Runs.cross (fun _ u j => Cell.pair (elem u) (index j)) dataField.entries dataField.len
    idx_program idx_len (fun _ _ _ _ _ h k => h.both k)

theorem order_len : Fits compiler (fun a => (order a).length) := by
  apply (dataField.len.times idx_len).mono
  intro i
  rw [order,List.length_product]
  exact le_rfl

def preserve (a : Case) (c : C a) (r : V a) (u : Trial a) :=
  Fast.Menu.every r fun _ p =>
    decide ((palette a).get u.2 (Fast.Menu.value p u.1) =
      (palette a).get c.2 (Fast.Menu.value p (nodes a none)))

variable {u : ∀ i, Trial (x i)}

theorem preserve_program (H : Runs t (fun i => key (x i) (c i)))
    (R : Runs t (fun i => second (x i) (r i))) (T : Runs t (fun i => ticket (x i) (u i))) :
    Runs t (fun i => Cell.flag (preserve (x i) (c i) (r i) (u i))) := by
  apply every (x:=x) (r:=r) _ R
  intro J s a _ p _ P
  have W := poly_program (x:=x.comp a) (w:=fun i => (u (a i)).1) (p:=p) P (T.pull a).fst
  have N := poly_program (x:=x.comp a) (w:=fun i => nodes (x (a i)) none) (p:=p) P
    (node_program (x:=x.comp a) (r:=fun _ => none) (none_addr _))
  have A := apply_program (x:=x.comp a) (j:=fun i => (u (a i)).2) (T.pull a).snd W
  have B := apply_program (x:=x.comp a) (j:=fun i => (c (a i)).2) (H.pull a).snd N
  exact shade_equal a _ _ A B

def pass (a : Case) (c : C a) (m : Fin a.n) (o : Color)
    (y z : U a) (r l : V a) (u : Trial a) :=
  decide ((palette a).get u.2 (mark a c m y z u.1) = o) && preserve a c r u && preserve a c l u

theorem pass_program (o : Color)
    (H : Runs t (fun i => key (x i) (c i))) (M : Runs t (fun i => index (m i)))
    (Y : Runs t (fun i => first (x i) (y i))) (Z : Runs t (fun i => first (x i) (z i)))
    (R : Runs t (fun i => second (x i) (r i))) (L : Runs t (fun i => second (x i) (l i)))
    (T : Runs t (fun i => ticket (x i) (u i))) :
    Runs t (fun i => Cell.flag (pass (x i) (c i) (m i) o (y i) (z i) (r i) (l i) (u i))) := by
  have W := marker (x:=x) (w:=fun i => (u i).1) (m:=m) (c:=c) (y:=y) (z:=z) H M Y Z T.fst
  have A := apply_program (x:=x) (j:=fun i => (u i).2) T.snd W
  have B := shade_equal x _ (fun _ => o) A (Runs.literal _)
  exact (B.and (preserve_program (x:=x) (c:=c) (r:=r) (u:=u) H R T)).and
    (preserve_program (x:=x) (c:=c) (r:=l) (u:=u) H L T)

theorem scan_find {A : Type} (p : A → Bool) (xs : List A) :
    (Fast.Menu.scan p xs).1 = xs.find? p := by
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    cases h : p z <;> simp [Fast.Menu.scan,List.find?_cons,h,ih]

#print axioms pass_program

end Hazard.Machine.Ink
