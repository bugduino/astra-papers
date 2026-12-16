import Families
import GraphOrder

/-!
A self-delimiting binary encoding of the common order and both marked
points. Rows of a Boolean matrix describe strict comparisons, followed
by two one-hot vectors. The bit bound applies to each fixed machine pair.
It concerns the length of the representation, not the running time of
a machine producing it.
-/
namespace Study003.Representation
noncomputable section
open Classical Tape Graph.Alloc

abbrev Cell (n : ℕ) := (Fin n × Fin n) ⊕ Fin n ⊕ Fin n

def index (n : ℕ) : Cell n ≃ Fin (n*n + (n+n)) :=
  (Equiv.sumCongr finProdFinEquiv finSumFinEquiv).trans finSumFinEquiv

def orderSize (xs : List Bool) := (xs.takeWhile id).length

def read {n : ℕ} (xs : List Bool) (a : Cell n) : Bool :=
  ((xs.drop (orderSize xs + 1))[(index n a).val]?).getD false

def pack (n : ℕ) (f : Cell n → Bool) : List Bool :=
  List.replicate n true ++ false :: List.ofFn (f ∘ (index n).symm)

theorem unpack (n : ℕ) (f : Cell n → Bool) : orderSize (pack n f) = n := by
  simp [orderSize,pack,List.takeWhile_append,List.takeWhile_replicate,List.takeWhile_cons]

theorem read_pack (n : ℕ) (f : Cell n → Bool) (a : Cell n) : read (pack n f) a = f a := by
  rw [read, unpack,pack]
  have h (xs : List Bool) : (List.replicate n true ++ false :: xs).drop (n+1) = xs := by
    simpa using List.drop_append (l₁ := List.replicate n true) (l₂ := false :: xs) 1
  rw [h,List.getElem?_ofFn,dif_pos (index n a).isLt]
  simp

def bitCost (n : ℕ) := n + (n*n + (n+n) + 1)

theorem size_pack (n : ℕ) (f : Cell n → Bool) : (pack n f).length = bitCost n := by
  simp [pack,bitCost]

variable {A : Type} [Fintype A]

def table (R : A → A → Prop) (z : Bool → A) : Cell (Fintype.card A) → Bool
  | .inl (i,j) => decide (R ((Fintype.equivFin A).symm i) ((Fintype.equivFin A).symm j))
  | .inr (.inl i) => decide ((Fintype.equivFin A).symm i = z false)
  | .inr (.inr i) => decide ((Fintype.equivFin A).symm i = z true)

def encode (R : A → A → Prop) (z : Bool → A) := pack _ (table R z)

def mark {n : ℕ} (b : Bool) (i : Fin n) : Cell n :=
  if b then .inr (.inr i) else .inr (.inl i)

theorem roundtrip (R : A → A → Prop) (z : Bool → A) :
    let e := Fintype.equivFin A
    orderSize (encode R z) = Fintype.card A ∧
    (∀ x y, read (n := Fintype.card A) (encode R z) (.inl (e x,e y)) = true ↔ R x y) ∧
    (∀ b x, read (encode R z) (mark b (e x)) = true ↔ x = z b) := by
  refine ⟨unpack _ _,?_,?_⟩
  · intro x y
    simp [encode,read_pack,table]
  · intro b x
    cases b <;> simp [encode,mark,read_pack,table]

variable (a b : Family)

def output (x : List Bool) : List Bool :=
  encode (Q (a.rows b x) (a.selector b x)) (p (a.rows b x) (a.selector b x))

def limit (n : ℕ) := bitCost (25 + 3080 * a.size b n)

theorem polynomial :
    Poly (limit a b) ∧ ∀ x : List Bool, (output a b x).length ≤ limit a b x.length := by
  have hh := (Poly.const 25).add ((Poly.const 3080).mul (a.size_poly b))
  refine ⟨hh.add (((hh.mul hh).add (hh.add hh)).add (.const 1)),fun x => ?_⟩
  obtain ⟨hn,_,hl,_⟩ := a.build b x
  have hs : Fintype.card (Vertex (a.rows b x) (a.selector b x)) ≤ 25 + 3080 * a.size b x.length :=
    (size hn (a.selector b x)).trans (by omega)
  rw [output,encode,size_pack,limit]
  exact Nat.add_le_add hs (Nat.add_le_add_right
    (Nat.add_le_add (Nat.mul_le_mul hs hs) (Nat.add_le_add hs hs)) 1)

#print axioms roundtrip
#print axioms polynomial

end
end Study003.Representation
