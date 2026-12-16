import SweepBinary

/-! The encoded work tape retains the exact contents of every stack,
including all trailing false bits. -/
namespace Study003.Sweep
open Blocks

variable {Q I : Type}

theorem cells_at (x : Stacks I) (i n : ℕ) {j : ℕ} (hj : j < n) :
    (cells x i n)[j]? = some (col x (i+j)) := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [cells,List.getElem?_cons_succ,ih _ (by omega),show i+1+j = i+(j+1) by omega]

namespace Processor
variable (p : Processor Q I) [Fintype I] [DecidableEq I]

noncomputable def readCell (I : Type) [Fintype I] [DecidableEq I] (t : Bits) (i : ℤ) :=
  (code I).get (pack (width I) t i)

theorem read_row (s : Q × Stacks I) (h i : ℕ) :
    readCell I (p.setup s h) i =
      if i < h then .data (col s.2 i) else .boundary := by
  rw [readCell,setup,packed]
  change (code I).get ((code I).put
    (((cells s.2 0 h).map Cell.data)[i]?.getD (code I).blank)) = _
  rw [(code I).read,List.getElem?_map]
  split
  next hi => rw [cells_at _ _ _ hi,zero_add]; rfl
  next hi => rw [List.getElem?_eq_none (by rw [cells_length]; omega)]; rfl

theorem read_left (s : Q × Stacks I) (h i : ℕ) :
    readCell I (p.setup s h) (Int.negSucc i) = .boundary := by
  rw [readCell,setup,packed]
  change (code I).get ((code I).put ([Cell.boundary][i]?.getD (code I).blank)) = _
  rw [(code I).read]
  cases i <;> rfl

theorem unique (q : Q) (h : ℕ) (x y : Stacks I) (hx : Fits x h) (hy : Fits y h)
    (eq : p.setup (q,x) h = p.setup (q,y) h) : x = y := by
  funext j
  apply List.ext_getElem?
  intro i
  by_cases hi : i < h
  · have H := congrArg (fun t => readCell I t i) eq
    simp only [read_row,hi,if_true,Cell.data.injEq] at H
    exact congrFun H j
  · rw [List.getElem?_eq_none ((hx j).trans (by omega)),
        List.getElem?_eq_none ((hy j).trans (by omega))]

#print axioms unique
end Processor

end Study003.Sweep
