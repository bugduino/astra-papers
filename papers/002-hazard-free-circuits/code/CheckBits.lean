import StackTable

/-! Small execution tests of the finite controller. These examples are
independent of the universal correctness proof in StackTable. -/
open Hazard.Machine Hazard.Machine.Binary

private def copyList : Code :=
  .fold .val .empty (.cons (.fst (.snd .val)) (.snd (.snd .val)))

private def nested : Code :=
  .fold .val .empty
    (.cons (.seq (.fst (.snd .val)) copyList) (.snd (.snd .val)))

private def examples : List (Code × Cell) :=
  [(.val, .nil), (.empty, Cell.num 2), (.fst .val, .nil),
   (.snd .val, .nil), (.fst .val, .pair (Cell.num 1) (Cell.num 2)),
   (.snd .val, .pair (Cell.num 1) (Cell.num 2)),
   (.test .val .empty (.cons .val .val), .nil),
   (.test .val .empty (.cons .val .val), Cell.num 2),
   (.cons .val .val, Cell.num 3),
   (copyList, .nil), (copyList, Cell.num 4),
   (nested, Cell.line [Cell.num 2, .nil, Cell.num 1])]

private def runTest (a : Code × Cell) : IO Unit := do
  let (p,x) := a
  let b := device (compile p)
  let (k,m) := b.runFor 50000 (b.initial,initialMemory (bits x))
  unless k.val.isEmpty && m.i.isEmpty && m.o == bits (run p x).1 do
    throw <| IO.userError "Bit-machine output disagrees with tree evaluation."

#eval show IO Unit from do
  examples.forM runTest
  IO.println s!"Checked {examples.length} bit-machine runs against tree evaluation."
