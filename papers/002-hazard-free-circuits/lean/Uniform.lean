import PairRespond

/-! Theorem 1 for numbered circuits. All preprocessing, message
tests and writing are part of the one program quantified here. -/
namespace Hazard.Machine
open Ink Recolor

theorem concrete : Palette C U V protocol choices key first second := by
  refine ⟨sound,small,few_choices,all_choices,choices_program,key_check,
    start_program,sends_program,replies_program,sends_len,replies_len,?_,?_⟩
  · intro J s x c m H M
    exact color_program (x:=x) (c:=c) (i:=m) H M
  · intro J s x c m o y z r l H M Y Z R L
    exact resolve_program (x:=x) (c:=c) (m:=m) (y:=y) (z:=z) (r:=r) (l:=l) o H M Y Z R L

theorem uniform : Uniform := uniform_of_tables schedule_program concrete

#print axioms concrete
#print axioms uniform

end Hazard.Machine
