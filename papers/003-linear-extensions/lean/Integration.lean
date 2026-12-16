import CheckCode
namespace Study003.Stream.Example
open Tape

/-- A zero-tick, zero-witness, accepting program on each side.
Exercise the token stream, its compact encoding and the full matrix. -/
def constant : Program :=
  let step : Instruction 1 := ⟨0,false,0,by simp⟩
  ⟨1,⟨0,0,#v[(step,step)]⟩,.num 0,.num 0⟩

def sample :=
  let x := Matrix.build constant constant []
  (Representation.orderSize x,x.length)

#guard (EndToEnd.run constant constant []).length == 3098
#guard (Binary.reduceBits constant constant []).length == 63597
#guard sample == (939,884539)

/-- A three-vertex fork. Its two incomparable maxima are marked.
Edges are in row-major order. -/
def fork :=
  [true,true,true,false,
   false,true,true, false,false,false, false,false,false,
   false,true,false, false,false,true]

#guard Domain.accepts fork
#guard !Domain.accepts []
#guard !Domain.accepts (fork ++ [false])
#guard !Domain.accepts (fork.dropLast)
#guard !Domain.accepts (fork.set 4 true)
#guard !Domain.accepts (fork.set 5 false)
#guard !Domain.accepts (fork.set 9 true)
#guard !Domain.accepts (fork.set 13 true)
#guard !Domain.accepts ((fork.set 14 false).set 13 true)
#guard !Domain.accepts ((fork.set 18 false).set 17 true)
#guard Language.check [] .leaf false (fun _ => false)
#guard !Language.check [] .leaf true (fun _ => false)
#guard !Language.check [] .order false (fun _ => true)

/-- The identity order has p₀ before p₁. Padding cannot be used to
introduce more witnesses for this permutation. -/
def inOrder (i : Fin (Uniform.width fork.length)) := decide (i.val ∈ [0,4,8])

#guard Language.check fork .order true inOrder
#guard !Language.check fork .order false inOrder
#guard !Language.check fork .order true (fun i => inOrder i || i.val == 9)
#guard Language.check fork .leaf true (fun i => decide (i.val ∈ [0,5,10,15]))
#guard Language.check fork .leaf false (fun i => decide (i.val ∈ [0,5,10,15]))

#guard (Bounded.run fork .order true inOrder).value
#guard !(Bounded.run fork .order false inOrder).value
#guard !(Bounded.run fork .order true (fun i => inOrder i || i.val == 9)).value
#guard (Bounded.run fork .leaf true (fun i => decide (i.val ∈ [0,5,10,15]))).value
#guard (Bounded.run fork .leaf false (fun i => decide (i.val ∈ [0,5,10,15]))).value
#guard !(Bounded.run (fork.set 4 true) .order true (fun _ => false)).value
#guard (Bounded.run (fork.set 4 true) .order false (fun _ => false)).value
#guard !((Bounded.coinsFor .order).play [] [false,false]).value
#guard ((Bounded.coinsFor .order).play [] [false,true]).value
#guard !((Bounded.coinsFor .order).play [] [true,true]).value
#guard ((Bounded.coinsFor .order).play fork (true::List.ofFn inOrder)).value

end Study003.Stream.Example
