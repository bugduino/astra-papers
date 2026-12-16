import EndToEnd

/-!
Give each used variable the index of its last occurrence in the list of
distinct names. The conversion is executable with equality on names,
including the case of repeated variables in a row.
-/
namespace Study003.Stream.Dense
open Compiler
open Emit (Row erase)
open Link (Atom Block gap)
variable {V W : Type}

def move (f : V → W) (x : Atom V) : Atom W := ⟨f x.var,x.positive⟩

def row (f : V → W) : Row V → Row W
  | .one x => .one (move f x)
  | .two x y => .two (move f x) (move f y)
  | .three x y z => .three (move f x) (move f y) (move f z)

noncomputable def block (f : V → W) (b : Block V) : Block W :=
  match erase b with
  | .one x => one (move f x)
  | .two x y => two (move f x) (move f y)
  | .three x y z => three (move f x) (move f y) (move f z)

theorem erased (f : V → W) (bs : List (Block V)) :
    (bs.map (block f)).map erase = (bs.map erase).map (row f) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons,ih]
    obtain ⟨_,_,r⟩ := b
    cases r <;> rfl

theorem symbols_map (f : V → W) (bs : List (Block V)) :
    (bs.map (block f)).flatMap vars = (bs.flatMap vars).map f := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.map_cons,List.flatMap_cons,ih,List.flatMap_cons,List.map_append]
    obtain ⟨_,_,r⟩ := b
    cases r <;> rfl

theorem sat_map (f : V → W) (bs : List (Block V)) (x : W → Bool) :
    sat x (bs.map (block f)) ↔ sat (x ∘ f) bs := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [List.map_cons,sat_cons,ih,sat_cons]
    obtain ⟨_,_,r⟩ := b
    cases r <;> rfl

theorem normal_map (e : V ≃ W) (bs : List (Block V)) (h : Normal bs) :
    Normal (bs.map (block e)) := by
  classical
  intro v
  obtain ⟨u,rfl⟩ := e.surjective v
  rw [symbols_map,List.count_map_of_injective _ _ e.injective]
  exact h u

theorem gap_map [Fintype V] [Fintype W] (e : V ≃ W) (bs : List (Block V)) (s : V) :
    gap (e s) (bs.map (block e)) = gap s bs := by
  let E := e.symm.arrowCongr (Equiv.refl Bool)
  exact gap_congr (E.subtypeEquiv (sat_map e bs)) (fun _ => rfl)

theorem normal_mem (bs : List (Block V)) (hn : Normal bs) (v : V) :
    v ∈ bs.flatMap vars := by
  classical
  exact List.count_pos_iff.mp (hn v).1

variable [DecidableEq V] (s : V) (rs : List (Row V))

def names := (s :: rs.flatMap symbols).dedup

def idx (v : V) : Fin (names s rs).length :=
  if h : (names s rs).idxOf v < (names s rs).length then ⟨_,h⟩
  else ⟨0,List.length_pos_of_ne_nil (by simp [names])⟩

def eqv (h : ∀ v, v ∈ rs.flatMap symbols) : V ≃ Fin (names s rs).length where
  toFun := idx s rs
  invFun := (names s rs).get
  left_inv v := by
    have H : (names s rs).idxOf v < (names s rs).length :=
      List.idxOf_lt_length_iff.mpr (by simp [names,h v])
    rw [idx,dif_pos H]
    exact List.idxOf_get H
  right_inv i := by
    have H := List.get_idxOf (List.nodup_dedup (s :: rs.flatMap symbols)) i
    change (names s rs).idxOf ((names s rs).get i) = i.val at H
    rw [idx,dif_pos (by rw [H]; exact i.isLt)]
    exact Fin.ext H

open Graph Graph.Alloc

def dense := Emit.emit (idx s rs s) (rs.map (row (idx s rs)))

theorem compact [Fintype V] (bs : List (Block V)) (hr : bs.map erase = rs)
    (hn : Normal bs) (d : ℕ) (hl : bs.length ≤ d)
    {tie positive : Prop} (ht : gap s bs = 0 ↔ tie) (hg : gap s bs > 0 ↔ positive) :
    (names s rs).length = Fintype.card V ∧
    Represents (dense s rs) (25+770*d) tie positive := by
  have ha (v : V) : v ∈ rs.flatMap symbols := by
    rw [← hr,erase_symbols]
    exact normal_mem bs hn v
  let e := eqv s rs ha
  have hc := Fintype.card_congr e
  rw [Fintype.card_fin] at hc
  let ys := bs.map (block e)
  have hy : Normal ys := normal_map e _ hn
  have hy' : ys.length ≤ d := by simpa [ys] using hl
  have he : gap (e s) ys = gap s bs := gap_map e bs s
  refine ⟨hc.symm,ys,e s,hy,Emit.wire_inj _,Alloc.covered hy _,?_,
    (Alloc.size hy _).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hy') _),
    exact_tests _ hy (he ▸ ht) (he ▸ hg)⟩
  rw [← Emit.emit_exact]
  change Emit.emit (e s) (rs.map (row e)) = _
  exact congrArg (Emit.emit (e s)) ((congrArg (List.map (row e)) hr.symm).trans (erased e bs).symm)

structure Indexed where
  size : ℕ
  sign : Fin size
  rows : List (Row (Fin size))

def index : Indexed :=
  ⟨(names s rs).length,idx s rs s,rs.map (row (idx s rs))⟩

def Indexed.output (v : Indexed) := Emit.emit v.sign v.rows

open Gates Tape
variable {n m k l : ℕ}

def keyDec (a : Circuit n m) (b : Circuit k l) (i : Fin m) (j : Fin l) :
    DecidableEq (Keys a b i j) := by
  letI : DecidableEq (Vars a b) := namesDec a b
  letI : DecidableEq (Tag (repeatCount (inputRows a b i j))) := by unfold Tag; infer_instance
  exact this

theorem index_length : (index s rs).rows.length = rs.length := List.length_map _

def reduce (a : Circuit n m) (b : Circuit k l) (i : Fin m) (j : Fin l) : Indexed :=
  letI : DecidableEq (Keys a b i j) := keyDec a b i j
  letI : DecidableEq (Vars a b) := namesDec a b
  let src := inputRows a b i j
  index (lastCopy src none) (normalizeRows src)

theorem reduce_correct (a : Circuit n m) (b : Circuit k l) (i : Fin m) (j : Fin l) :
    let v := reduce a b i j
    v.size ≤ 3 * budget n m k l ∧ v.rows.length ≤ 4 * budget n m k l ∧
    Represents v.output (25 + 770 * (4 * budget n m k l))
      (Fintype.card (a.Accepted i) = Fintype.card (b.Accepted j))
      (Fintype.card (a.Accepted i) > Fintype.card (b.Accepted j)) := by
  letI : DecidableEq (Keys a b i j) := keyDec a b i j
  obtain ⟨bs,hr,hn,hl,hc,hg⟩ := concrete a b i j
  have H := compact (outputSign a b i j) _ bs hr hn _ hl
    (tie := Fintype.card (a.Accepted i) = Fintype.card (b.Accepted j))
    (positive := Fintype.card (a.Accepted i) > Fintype.card (b.Accepted j))
    (by rw [hg,sub_eq_zero]; norm_cast) (by rw [hg,gt_iff_lt,sub_pos]; norm_cast)
  refine ⟨H.1.le.trans hc,?_,H.2⟩
  have h : (outputRows a b i j).length ≤ 4 * budget n m k l := by
    rw [← hr,List.length_map]
    exact hl
  exact (index_length (outputSign a b i j) (outputRows a b i j)).le.trans h

variable (a b : Program)

def instanceOf (x : List Bool) :=
  let u := a.generate x
  let v := b.generate x
  reduce u.gates v.gates u.output v.output

theorem instance_correct (x : List Bool) :
    let v := instanceOf a b x
    let d := a.family.size b.family x.length
    v.size ≤ 3*d ∧ v.rows.length ≤ 4*d ∧
    Represents v.output (a.family.vertices b.family x.length)
      (a.family.accepted x = b.family.accepted x)
      (a.family.accepted x > b.family.accepted x) := by
  obtain ⟨hl,hr,he⟩ := reduce_correct (a.generate x).gates (b.generate x).gates
    (a.generate x).output (b.generate x).output
  rw [a.generated_count,b.generated_count] at he
  have hd := EndToEnd.budget_bound a b x
  have hu := Nat.mul_le_mul_left 4 hd
  exact ⟨hl.trans (Nat.mul_le_mul_left 3 hd),hr.trans hu,
    Stream.mono he (Nat.add_le_add_left (Nat.mul_le_mul_left _ hu) _)⟩

#print axioms instance_correct

end Study003.Stream.Dense
