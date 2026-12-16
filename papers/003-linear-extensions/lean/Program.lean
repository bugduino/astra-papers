import Deterministic
import Emission

/-!
Run the finite circuit-to-order transformation, including emission of
the two marked names and the adjacency lists. The statement refers to
the rows that the program actually returns, up to injective renaming.
-/
namespace Study003.Stream
open Gates Compiler Graph Graph.Alloc
open Link (Block gap)
variable {n m k l : ℕ}

def generate (a : Circuit n m) (b : Circuit k l) (i : Fin m) (j : Fin l) :=
  Emit.emit (outputSign a b i j) (outputRows a b i j)

/-- Covering the entire alphabet of actual neighbors rules out hidden
isolated vertices in the change of names. The length of the list of
rows counts all lower vertices, including identical neighborhoods. -/
def Represents {V : Type} [Fintype V] (out : Emit.Output V)
    (bound : ℕ) (tie positive : Prop) : Prop :=
  ∃ (bs : List (Block V)) (s : V),
    Normal bs ∧
    Function.Injective (Emit.wire bs) ∧ (∀ u, ∃ i, Rel (graph bs s) i u) ∧
    out = ⟨Emit.wire bs (Z bs false),Emit.wire bs (Z bs true),
      Emit.rename (Emit.wire bs) (graph bs s)⟩ ∧
    Fintype.card (Vertex bs s) ≤ bound ∧
    ExactTests (Q bs s) (p bs s false) (p bs s true) tie positive

theorem correct (a : Circuit n m) (b : Circuit k l) (i : Fin m) (j : Fin l) :
    Represents (generate a b i j) (25 + 770 * (4 * budget n m k l))
      (Fintype.card (a.Accepted i) = Fintype.card (b.Accepted j))
      (Fintype.card (a.Accepted i) > Fintype.card (b.Accepted j)) := by
  obtain ⟨bs,hr,hn,hl,_,hg⟩ := concrete a b i j
  let s := outputSign a b i j
  refine ⟨bs,s,hn,Emit.wire_inj _,Alloc.covered hn _,?_,
    (Alloc.size hn _).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hl) _),
    exact_tests s hn ?_ ?_⟩
  · rw [generate,← hr,Emit.emit_exact]
  · rw [show gap s bs = _ from hg,sub_eq_zero]
    norm_cast
  · rw [show gap s bs = _ from hg,gt_iff_lt,sub_pos]
    norm_cast

#print axioms correct

theorem mono {V : Type} [Fintype V] {out : Emit.Output V} {u v : ℕ} {a b : Prop}
    (h : Represents out u a b) (le : u ≤ v) : Represents out v a b := by
  obtain ⟨bs,s,hn,hi,hc,he,hv,ht⟩ := h
  exact ⟨bs,s,hn,hi,hc,he,hv.trans le,ht⟩

def fromVerifier (a b : Verifier) :=
  generate a.test b.test a.index b.index

theorem verifier (a b : Verifier) (r : ℕ) (ha : a.Bounded r) (hb : b.Bounded r) :
    Represents (fromVerifier a b) (25 + 770 * (4 * Verifier.bound r))
      (a.count = b.count) (a.count > b.count) := by
  have hx := correct a.test b.test a.index b.index
  rw [a.count_eq,b.count_eq] at hx
  refine mono hx ?_
  have h₀ := a.gates_bound ha
  have h₁ := b.gates_bound hb
  unfold budget Verifier.bound
  omega

open Tape

def problem (a b : Family) (x : List Bool) :=
  fromVerifier (a.circuit x) (b.circuit x)

theorem machines (a b : Family) :
    Poly (a.vertices b) ∧ ∀ x : List Bool,
      Represents (problem a b x) (a.vertices b x.length)
        (a.accepted x = b.accepted x) (a.accepted x > b.accepted x) := by
  refine ⟨(a.reduction b).1,fun x => ?_⟩
  have big (p : Verifier) {r s : ℕ} (h : p.Bounded r) (le : r ≤ s) : p.Bounded s :=
    ⟨h.1.trans le,h.2.1.trans le,h.2.2.trans le⟩
  have hp (m : Family) : (m.circuit x).Bounded (m.resource x.length) :=
    Tape.bounded _ _ _
  have hx := verifier (a.circuit x) (b.circuit x) (a.resource x.length + b.resource x.length)
    (big _ (hp a) (Nat.le_add_right _ _)) (big _ (hp b) (Nat.le_add_left _ _))
  rw [a.accepted_eq,b.accepted_eq] at hx
  exact hx

#print axioms machines

end Study003.Stream
