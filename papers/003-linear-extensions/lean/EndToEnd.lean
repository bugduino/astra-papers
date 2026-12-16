import StreamWork
import Programs
import EmitBits

/-!
One compiler for the four comparisons. A source program contains a
finite transition table and polynomial expressions for its witness
length and clock. The output alphabet is made of tagged variable names,
counters, Boolean signs and separators. We bound structural work in
the three passes. See SourceWork, StreamWork and EmitBound for the
respective charges and for the exact output-transducer clock.
-/
namespace Study003.Stream
open Gates Compiler Tape
namespace EndToEnd
variable (a b : Program) (x : List Bool)

def run :=
  let u := a.generate x
  let v := b.generate x
  letI := namesDec u.gates v.gates
  let rs := inputRows u.gates v.gates u.output v.output
  Emit.Stream.Bits.fastOutput (lastCopy rs none) (normalizeRows rs)

def work :=
  let u := a.generate x
  let v := b.generate x
  let rs := outputRows u.gates v.gates u.output v.output
  a.work x + b.work x + middle u.gates v.gates u.output v.output +
    rs.length + Emit.Stream.budget rs

def limit (n : ℕ) :=
  let d := a.family.size b.family n
  a.limit n + b.limit n + middleLimit d + 4*d + (35+1544*(4*d))

theorem poly : Poly (limit a b) := by
  have h := a.family.size_poly b.family
  have ht := (Poly.const 4).mul h
  exact ((((a.generation.1.add b.generation.1).add (middle_poly h)).add ht).add
    ((Poly.const 35).add ((Poly.const 1544).mul ht)))

theorem budget_bound :
    budget (a.width.eval x.length) (a.generate x).wires
      (b.width.eval x.length) (b.generate x).wires ≤ a.family.size b.family x.length := by
  let d := a.family.resource x.length + b.family.resource x.length
  have hi (p : Program) (h : p.family.resource x.length ≤ d) :
      (p.generate x).wires - p.width.eval x.length ≤ d + d*d ∧
        p.width.eval x.length ≤ d := by
    have H : (p.family.circuit x).Bounded (p.family.resource x.length) := Tape.bounded _ _ _
    exact Verifier.gates_bound _ ⟨H.1.trans h,H.2.1.trans h,H.2.2.trans h⟩
  have ha := hi a (Nat.le_add_right ..)
  have hb := hi b (Nat.le_add_left ..)
  change _ ≤ Verifier.bound d
  unfold budget Verifier.bound
  omega

theorem work_bound : work a b x ≤ limit a b x.length := by
  let u := a.generate x
  let v := b.generate x
  have h := budget_bound a b x
  obtain ⟨bs,hr,_,hl,_⟩ := concrete u.gates v.gates u.output v.output
  have hs : (outputRows u.gates v.gates u.output v.output).length ≤
      4 * a.family.size b.family x.length := by
    rw [← hr, List.length_map]
    exact hl.trans (Nat.mul_le_mul_left 4 h)
  unfold work limit
  dsimp only
  rw [Emit.Stream.budget_eq]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add ((a.generation.2 x).1) ((b.generation.2 x).1))
    (middle_bound _ _ _ _ _ h)) hs) (Nat.add_le_add_left (Nat.mul_le_mul_left _ hs) _)

#print axioms work_bound

theorem reduction :
    Poly (limit a b) ∧ Poly (a.family.vertices b.family) ∧
    ∀ z : List Bool, work a b z ≤ limit a b z.length ∧
      ∃ out, run a b z = Emit.Stream.render out ∧
        Represents out (a.family.vertices b.family z.length)
          (a.family.accepted z = b.family.accepted z)
          (a.family.accepted z > b.family.accepted z) := by
  refine ⟨poly _ _,(machines a.family b.family).1,fun z =>
    ⟨work_bound _ _ z,problem a.family b.family z,?_,(machines _ _).2 z⟩⟩
  exact (Emit.Stream.Bits.fastOutput_eq _ _).trans (Emit.Stream.output_eq _ _)

#print axioms reduction

end EndToEnd
end Study003.Stream
