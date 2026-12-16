import Dense
import EmitBits

/-!
The binary map includes its own header. No external dictionary or
choice of a vertex numbering is required by the reader. Both marked
vertices and every row of the graph are recovered from the bits.
-/
namespace Study003.Stream.Binary
open Dense Tape
open Emit.Stream.Bits

abbrev Packet := Σ n : ℕ, Emit.Output (Fin n)

def write (v : Indexed) := unary v.size ++ serialize v.sign v.rows

def parse (xs : List Bool) : Option Packet :=
  let p := readNat xs
  (read p.1 p.2).map (fun r => ⟨p.1,r⟩)

theorem roundtrip (v : Indexed) : parse (write v) = some ⟨v.size,v.output⟩ := by
  unfold parse write
  rw [read_unary]
  simp only [read_serialize,Option.map_some]
  rfl

def bound (d : ℕ) := 3*d+1 + 33000*(3*d + 4*d + 1)^2

theorem unary_size (n : ℕ) : (unary n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [unary,ih]

theorem length_bound (v : Indexed) (d : ℕ) (hv : v.size ≤ 3*d)
    (hr : v.rows.length ≤ 4*d) : (write v).length ≤ bound d := by
  have h := serialize_limit v.sign v.rows
  have hc := total_limit v.size v.rows.length
  have e : 33000*(v.size+v.rows.length+1)^2 ≤ 33000*(3*d+4*d+1)^2 := by gcongr
  rw [write,List.length_append,unary_size,bound]
  omega

variable (a b : Program)
def reduceBits (x : List Bool) := write (instanceOf a b x)
def limit (n : ℕ) := bound (a.family.size b.family n)

theorem poly : Poly (limit a b) := by
  have h := a.family.size_poly b.family
  have u := (Poly.const 3).mul h
  have v := (u.add ((Poly.const 4).mul h)).add (.const 1)
  unfold limit bound
  simp only [pow_two]
  exact (u.add (.const 1)).add ((Poly.const 33000).mul (v.mul v))

/-- A packet decodes to an adjacency list on the names that occur in
its rows. The order and all degree and comparison claims belong to
that list, up to the injective change of names in Represents. -/
theorem binary :
    Poly (limit a b) ∧ ∀ x : List Bool,
      (reduceBits a b x).length ≤ limit a b x.length ∧
      ∃ z : Packet, parse (reduceBits a b x) = some z ∧
        Represents z.2 (a.family.vertices b.family x.length)
          (a.family.accepted x = b.family.accepted x)
          (a.family.accepted x > b.family.accepted x) := by
  refine ⟨poly _ _,fun x => ?_⟩
  obtain ⟨hv,hr,he⟩ := instance_correct a b x
  exact ⟨length_bound _ _ hv hr,_,roundtrip _,he⟩

#print axioms binary

end Study003.Stream.Binary
