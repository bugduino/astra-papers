import LayoutPlan

/-! Compile both matrix writers all the way from signed, numbered
source rows. The prefix scans also produce the marked path endpoint. -/
namespace Study003.Stacks.Layout
open Fast Graph Emit
variable {A : Type} [Size A] [Wire A] {n : A → ℕ}
  {s : ∀ a, Fin (n a)} {xs : ∀ a, List (Emit.Row (Fin (n a)))}

theorem Source.endOf (h : Source s xs) :
    Fast (fun x => ((plan 0 0 (xs x)).map Ticket.steps).sum) :=
  ((same.pair h.len).trans h.offset).cast fun x => (plan_cost 0 0 (xs x)).symm

theorem Source.output (h : Source s xs) {d : A → Address} (hd : Fast d) :
    Sheet (fun x => rename (emit (s x) (xs x)).rows) d := by
  have P := (const zero).plus h.endOf
  have L := direct_link hd (paths (n:=n) P) (paths (P.trans inc)) (vars h.sign)
  have Z : Sheet (fun x => rename (Emit.Stream.first (ι:=Fin (n x)))) d :=
    Sheet.single hd (Sheet.Line.cons (paths (n:=n) (const zero) true) (Sheet.Line.nil hd))
  have J := appendRows (appendRows Z (appendRows (h.pass .links hd) L)) (h.pass .literals hd)
  convert J using 1
  funext x
  dsimp only [emit]
  rw [run_path,run_lits 0]
  rfl

theorem span_rename {m : ℕ} (rs : Rows (Name (Fin m))) (i : ℕ) :
    spanAt (rename rs) i = spanAt rs i := by
  simp only [spanAt,rename,List.getElem?_map]
  cases rs[i]? <;> simp

theorem value_rename {m : ℕ} (rs : Rows (Name (Fin m))) (d : Name (Fin m)) (p : Place) :
    value (rename rs) (code d) p = code (value rs d p) := by
  simp only [value,rename,List.getElem?_map]
  cases rs[p.1]? with
  | none => simp
  | some r =>
    change ((r.map code)[p.2]?).getD (code d) = code (r[p.2]?.getD d)
    rw [List.getElem?_map]
    cases r[p.2]? <;> rfl

theorem Source.addresses (h : Source s xs) : Addresses (fun x => emit (s x) (xs x)) := by
  have P : Fast (fun x => lastIndex 0 (plan 0 0 (xs x))) :=
    (((const zero).plus h.endOf).trans inc).cast fun _ => (last_eq ..).symm
  have e := paths (n:=n) P
  have H := h.output (e false)
  exact ⟨H.rows.cast (fun x => List.length_map _),H.width.cast (fun _ => span_rename ..),
    H.cell.cast (fun _ => value_rename ..),e false,e true⟩

open Study003.Stream Tape

abbrev Numbered (p q : Program) :=
  Source (n:=fun x => (Dense.instanceOf p q x).size)
    (fun x => (Dense.instanceOf p q x).sign)
    (fun x => (Dense.instanceOf p q x).rows)

theorem write_numbered {p q : Program} (h : Numbered p q) :
    Feed.Writes (Matrix.build p q) ∧ Feed.Writes (Paired.paired p q) :=
  write_addresses (p:=p) (q:=q) h.addresses

#print axioms write_numbered

end Study003.Stacks.Layout
