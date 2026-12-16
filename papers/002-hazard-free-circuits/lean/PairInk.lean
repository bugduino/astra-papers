import PairSchedule
import Requests
import ColorClock

/-! The palette field and two exhaustive tables of functions on the
alphabet. The length bound depends on the block width alone. -/
namespace Hazard.Machine.Ink
open Cell Build BinaryField Recolor Packing Public
variable {I : Type} {t : Task I} {x : Access t compiler}

def degree (x : Case) := 16*(x.width+1)^5
abbrev modulus (x : Case) := Elem.modulus (degree x)
abbrev K (x : Case) := Elem (modulus x)
def letters (x : Case) := Elem.entries (modulus x)
def shades (x : Case) := Greedy.colors (letters x)
def paint (x : Case) (f : K x → Color) := series (fun z => shade (f z)) (letters x)

theorem dataField : FieldData compiler modulus :=
  FieldData.construct ((Count.const 16).times (width_count.succ.fixedPow 5))
    (fun x => by change 0 < 16*(x.width+1)^5; positivity)

theorem nd (x : Case) : (letters x).Nodup := List.nodup_dedup _
theorem full (x : Case) (i : K x) : i ∈ letters x := Elem.mem_entries _
theorem card (x : Case) : (letters x).length = Fintype.card (K x) :=
  full_length (nd x) (full x)
theorem card_le (x : Case) : (letters x).length ≤ 32*(x.width+1)^5 := by
  rw [card]
  exact (Elem.dimension (degree x) (by unfold degree;positivity)).2.trans
    (by unfold degree;rw [← mul_assoc];exact le_rfl)

theorem two_len : Fits compiler (fun x => 2^(letters x).length) :=
  (liftSmall (Costed.exp_width 32 5)).mono fun x =>
    Nat.pow_le_pow_right (by decide) (card_le x)
theorem three_len : Fits compiler (fun x => 3^(letters x).length) :=
  (two_len.times two_len).mono fun x => by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _

theorem shades_len : Fits compiler (fun x => (shades x).length) := by
  simpa only [shades,Greedy.colors,functions_length,List.length_cons,List.length_nil] using three_len

theorem shades_program : Runs compiler (fun i => series (paint i) (shades i)) :=
  Runs.vectors (fun _ => Color.U) dataField.entries dataField.len
    (ys:=fun _ => [Color.A,.B,.U]) (d:=fun _ => shade)
    (Runs.literal _) (.const 3) (fun _ => by exact Nat.succ_pos 2) nd three_len

theorem shade_equal : Checks t (fun _ => shade) := by
  intro J s a u v h k
  apply ((h.fst.iff k.fst).and (h.snd.iff k.snd)).cast
  intro j
  cases u j <;> cases v j <;> rfl

theorem lookup {f : ∀ i, K (x i) → Cell} {p : ∀ i, K (x i)}
    (h : Runs t (fun i => series (f i) (letters (x i)))) (u : Runs t (fun i => elem (p i))) :
    Runs t (fun i => f i (p i)) := by
  let j (i : I) : Fin (letters (x i)).length :=
    ⟨_,List.idxOf_lt_length_iff.mpr (full (x i) (p i))⟩
  have P := Checks.pos ((dataField.pull x).equal) (dataField.entries.pull x)
    (dataField.len.pull x) u
  exact (Runs.present h j P).cast fun i => congrArg (f i) (List.getElem_idxOf (j i).isLt)

theorem readPaint {f : ∀ i, K (x i) → Color} {p : ∀ i, K (x i)}
    (h : Runs t (fun i => paint (x i) (f i))) (u : Runs t (fun i => elem (p i))) :
    Runs t (fun i => shade (f i (p i))) :=
  lookup (x:=x) (f:=fun i z => shade (f i z)) (p:=p) h u

theorem plain : Runs compiler (fun i => paint i (fun _ => .U)) :=
  Runs.mapList (fun _ _ => shade .U) dataField.entries dataField.len
    (fun _ _ _ _ => Runs.literal _)

#print axioms shades_program

end Hazard.Machine.Ink
