import LayoutCompress

/-! The matrix program needs only the length, row number, equality
and marked-token tests on the uncompressed stream of entries. -/
namespace Study003.Stacks.Layout
open Fast Stream.Matrix Graph
variable {A : Type} [Size A] [Wire A] {V : A → Type} [∀ a, DecidableEq (V a)]
  {rs : ∀ a, Rows (V a)} {x y : ∀ a, V a}

structure Tokens (rs : ∀ a, Rows (V a)) (x y : ∀ a, V a) where
  row : A → ℕ → ℕ
  eq : A → ℕ → ℕ → Bool
  l : A → ℕ → Bool
  r : A → ℕ → Bool
  rows : Fast (fun a => (rs a).length)
  count : Fast (fun a => (rs a).flatten.length)
  whichRow : Fast (fun z : A × ℕ => row z.1 z.2)
  equal : Fast (fun z : (A × ℕ) × ℕ => eq z.1.1 z.1.2 z.2)
  fst : Fast (fun z : A × ℕ => l z.1 z.2)
  snd : Fast (fun z : A × ℕ => r z.1 z.2)
  member : ∀ a (i : Fin (rs a).length) (v : V a), v ∈ (rs a).get i ↔
    ∃ j : Fin (rs a).flatten.length, row a j.val = i.val ∧ (rs a).flatten.get j = v
  compare : ∀ a (i j : Fin (rs a).flatten.length),
    eq a i.val j.val = decide ((rs a).flatten.get i = (rs a).flatten.get j)
  left : ∀ a (i : Fin (rs a).flatten.length), l a i.val = decide ((rs a).flatten.get i = x a)
  right : ∀ a (i : Fin (rs a).flatten.length), r a i.val = decide ((rs a).flatten.get i = y a)

namespace Tokens
variable (t : Tokens rs x y)

def inRow (a : A) (i j : ℕ) :=
  finds (rs a).flatten.length fun k => decide (t.row a k = i) && t.eq a k j

omit [Wire A] in
theorem inRow_eq (a : A) (i : Fin (rs a).length) (j : Fin (rs a).flatten.length) :
    t.inRow a i.val j.val = decide ((rs a).flatten.get j ∈ (rs a).get i) := by
  apply Bool.eq_iff_iff.mpr
  simp only [inRow, finds_iff, Bool.and_eq_true, t.compare, decide_eq_true_eq,t.member]

theorem inRow_fast :
    Fast (fun z : (A × ℕ) × ℕ => t.inRow z.1.1 z.1.2 z.2) := by
  have a : Fast (fun z : ((A × ℕ) × ℕ) × ℕ => z.1.1.1) :=
    first.trans (first.trans first)
  have i : Fast (fun z : ((A × ℕ) × ℕ) × ℕ => z.1.1.2) :=
    first.trans (first.trans second)
  have j : Fast (fun z : ((A × ℕ) × ℕ) × ℕ => z.1.2) := first.trans second
  have k : Fast (fun z : ((A × ℕ) × ℕ) × ℕ => z.2) := second
  have ak := a.pair k
  exact search (first.trans (first.trans t.count))
    (((ak.trans t.whichRow).eq i).both ((ak.pair j).trans t.equal))

def mask (a : A) := lastAt (rs a).flatten.length (t.eq a)

theorem mask_fast : Fast (fun z : A × ℕ => t.mask z.1 z.2) :=
  last_fast (eq:=t.eq) t.count t.equal

omit [Wire A] in
theorem mask_ok (a : A) (i : Fin (rs a).flatten.length) :
    t.mask a i.val = true ↔ (rs a).flatten.get i ∉ (rs a).flatten.drop (i.val+1) :=
  lastAt_eq _ _ (t.compare a) i

include t in
theorem map_fast (p : ∀ a, V a → Bool) {d : A × ℕ → Bool} (hd : Fast d)
    (ok : ∀ a (i : Fin (rs a).flatten.length), d (a,i.val) = p a ((rs a).flatten.get i)) :
    Fast (fun a => (ids (rs a)).map (p a)) :=
  (compact_fast t.count t.mask_fast hd).cast fun a =>
    compact_eq _ _ _ (p a) (t.mask_ok a) (ok a)

include t in
theorem names_fast : Fast (fun a => (ids (rs a)).length) :=
  ((t.map_fast (fun _ _ => true) (const (flag true)) (by intros; rfl)).trans len).cast
    (fun _ => List.length_map _)

def byRow (a : A) (i : ℕ) :=
  compact (rs a).flatten.length (t.mask a) (t.inRow a i)

theorem edge_bits : Fast (fun z : A × ℕ => t.byRow z.1 z.2) := by
  have K : Fast (fun z : (A × ℕ) × ℕ => t.mask z.1.1 z.2) :=
    ((first.trans first).pair second).trans t.mask_fast
  exact compact_fast (first.trans t.count) K t.inRow_fast

omit [Wire A] in
theorem byRow_eq (a : A) (i : Fin (rs a).length) :
    t.byRow a i.val = (ids (rs a)).map (fun v => decide (v ∈ (rs a).get i)) :=
  compact_eq _ _ _ _ (t.mask_ok a) (t.inRow_eq a i)

private theorem read_map {U : Type} (s : List U) (p : U → Bool) (i : Fin s.length) :
    (s.map p)[i.val]?.getD false = p (s.get i) := by
  rw [List.getElem?_map,List.getElem?_eq_getElem i.isLt]
  rfl

def access : Access rs x y where
  hit a i j := (t.byRow a i)[j]?.getD false
  l a i := ((ids (rs a)).map (fun v => decide (v = x a)))[i]?.getD false
  r a i := ((ids (rs a)).map (fun v => decide (v = y a)))[i]?.getD false
  rows := t.rows
  names := t.names_fast
  edges := (t.edge_bits.par same).trans index
  fst := ((t.map_fast (fun a v => decide (v = x a)) t.fst t.left).par same).trans index
  snd := ((t.map_fast (fun a v => decide (v = y a)) t.snd t.right).par same).trans index
  edge a i j := by rw [t.byRow_eq a i]; exact read_map _ _ _
  left a i := read_map _ _ _
  right a i := read_map _ _ _

end Tokens
open Stream Tape

abbrev Raw (p q : Program) :=
  Tokens (V:=fun i => Emit.Name (Fin (Dense.instanceOf p q i).size))
    (fun i => (Dense.instanceOf p q i).output.rows)
    (fun i => (Dense.instanceOf p q i).output.first)
    (fun i => (Dense.instanceOf p q i).output.second)

theorem final_tokens {p q : Program} (h : Raw p q) :
    Feed.Writes (Stream.Matrix.build p q) := final_pass h.access

#print axioms final_tokens

end Study003.Stacks.Layout
