import PairInk

/-! A boolean table encodes the subset in a request. Assignments
outside that subset still count as separate requests. -/
namespace Hazard.Machine.Ink
open Cell Build BinaryField Recolor Packing Public
variable {I : Type} {t : Task I} {x : Access t compiler}

def supportOf (a : Case) (f : K a → Bool) := Finset.univ.filter fun z => f z
def mask (a : Case) (s : Finset (K a)) :=
  series (fun z => Cell.flag (decide (z ∈ s))) (letters a)
def sets (a : Case) := (functions [true,false] false (letters a)).map (supportOf a)
def request (a : Case) := prod (mask a) (paint a)
def allRows (a : Case) := sets a ×ˢ shades a

theorem sets_program : Runs compiler (fun a => series (mask a) (sets a)) := by
  have H := Runs.vectors (fun _ => false) dataField.entries dataField.len
    (ys:=fun _ => [true,false]) (d:=fun _ => Cell.flag)
    (Runs.literal _) (.const 2) (fun _ => Nat.succ_pos 1) nd two_len
  apply H.cast
  intro i
  simp [vectors,sets,series,mask,supportOf,letters,Function.comp_def]

theorem sets_len : Fits compiler (fun a => (sets a).length) := by
  simpa only [sets,List.length_map,functions_length,List.length_cons,List.length_nil] using two_len

theorem allRows_len : Fits compiler (fun a => (allRows a).length) := by
  simpa only [allRows,List.length_product] using sets_len.times shades_len

theorem allRows_program : Runs compiler (fun a => series (request a) (allRows a)) :=
  Runs.cross (fun a s f => Cell.pair (mask a s) (paint a f))
    sets_program sets_len shades_program shades_len (fun _ _ _ _ _ u v => u.both v)

theorem allRows_full (a : Case) (r : Request (K a)) : r ∈ allRows a := by
  refine List.mem_product.mpr ⟨List.mem_map.mpr ⟨fun z => decide (z ∈ r.1),?_,?_⟩,?_⟩
  · exact functions_full false (by decide : ∀ b : Bool, b ∈ [true,false]) (full a) _
  · ext
    simp [supportOf]
  · exact functions_full Color.U (by decide : ∀ c : Color, c ∈ [Color.A,.B,.U]) (full a) _

theorem allRows_unique (a : Case) : (allRows a).Nodup := by
  apply Costed.single _ _ (allRows_full a)
  rw [allRows,List.length_product,sets,List.length_map,functions_length,shades,
    Greedy.colors,functions_length,card,Fintype.card_prod,Fintype.card_finset,
    Fintype.card_fun,color_card]
  rfl

theorem member {s : ∀ i, Finset (K (x i))} {p : ∀ i, K (x i)}
    (h : Runs t (fun i => mask (x i) (s i))) (u : Runs t (fun i => elem (p i))) :
    Runs t (fun i => Cell.flag (decide (p i ∈ s i))) :=
  lookup (x:=x) (f:=fun i z => Cell.flag (decide (z ∈ s i))) (p:=p) h u

theorem size {s : ∀ i, Finset (K (x i))}
    (h : Runs t (fun i => mask (x i) (s i))) : Count t (fun i => (s i).card) := by
  let l (i : I) := (letters (x i)).filter fun z => decide (z ∈ s i)
  have L : Fits t (fun i => (l i).length) :=
    (dataField.len.pull x).mono fun _ => List.length_filter_le ..
  have H : Runs t (fun i => series elem (l i)) := by
    apply Runs.select _ (dataField.entries.pull x) (dataField.len.pull x)
    exact fun a z _ u => member (x:=x.comp a) (s:=fun j => s (a j)) (p:=z) (h.pull a) u
  have E (i : I) : (l i).length = (s i).card := by
    have Q : (l i).toFinset = s i := by ext;simp [l,full]
    rw [← List.toFinset_card_of_nodup ((nd (x i)).filter _),Q]
  simpa only [E] using H.length L

theorem matches_program {r : ∀ i, Request (K (x i))} {f : ∀ i, K (x i) → Color}
    (h : Runs t (fun i => request (x i) (r i))) (F : Runs t (fun i => paint (x i) (f i))) :
    Runs t (fun i => Cell.flag (Greedy.ok (f i) (r i))) := by
  let p (i : I) (z : K (x i)) := !decide (z ∈ (r i).1) || decide (f i z = (r i).2 z)
  have D : Runs t (fun i => Cell.flag ((letters (x i)).all (p i))) := by
    apply Runs.all _ (dataField.entries.pull x) (dataField.len.pull x)
    intro J s a z _ u
    have A := member (x:=x.comp a) (s:=fun j => (r (a j)).1) (p:=z) (h.pull a).fst u
    have B := readPaint (x:=x.comp a) (f:=fun j => f (a j)) (p:=z) (F.pull a) u
    have C := readPaint (x:=x.comp a) (f:=fun j => (r (a j)).2) (p:=z) (h.pull a).snd u
    exact A.neg.or (shade_equal a _ _ B C)
  apply D.cast
  intro i
  apply congrArg Cell.flag
  apply Bool.eq_iff_iff.mpr
  simp [p,full,Greedy.ok,imp_iff_not_or]

#print axioms matches_program

end Hazard.Machine.Ink
