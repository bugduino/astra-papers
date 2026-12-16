import EmitBits

namespace Study003.Emit.Stream.Bits.Tests

/-- A single pin on variable 0 is the smallest inhabited normal instance. -/
def small : List (Row (Fin 1)) := [.one ⟨0,true⟩]

#guard (cycles 0 small, (fastOutput 0 small).length, (serialize 0 small).length) == (235,176,912)
#guard (read 1 (serialize 0 small)).map (fun q => (q.first,q.second,q.rows.length)) ==
  some ((.path 6,false),(.path 6,true),39)

/-- Exercise all arities and both signs, with repeated input rows. -/
def mixed : List (Row (Fin 3)) := [
  .three ⟨0,true⟩ ⟨1,false⟩ ⟨2,true⟩, .two ⟨1,true⟩ ⟨0,false⟩,
  .one ⟨2,true⟩, .one ⟨2,true⟩]

#guard (read 3 (serialize 1 mixed)).map (fun q => (q.first,q.second,q.rows)) ==
  some ((emit 1 mixed).first, (emit 1 mixed).second, (emit 1 mixed).rows)

end Study003.Emit.Stream.Bits.Tests
