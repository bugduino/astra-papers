import BinaryMembership

/-! A deterministic binary transducer for any string function compiled
to the bounded stack language. Each output block decodes locally to a
bit or the end of the word. The machine is run on the original instance
alone. Unused witness positions are supplied by blank cells. -/
namespace Study003.Feed
open Blocks Sweep Tape Gates

def noCoins (n : ℕ) : Env n := fun _ => false

theorem unused (xs : List Bool) (n : ℕ) (i : ℤ) :
    Sum.elim id (noCoins n) (load xs n i) = Sum.elim id (noCoins 0) (load xs 0 i) := by
  simp only [load]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split_ifs <;> rfl

structure Writer where
  states : ℕ
  machine : Machine states
  width : ℕ
  pos : 0 < width
  get : Letter width → Option Bool
  blank : get zero = none
  time : ℕ → ℕ
  poly : Poly time

def Writer.output (w : Writer) (xs : List Bool) (i : ℕ) :=
  let v := initial w.machine (load xs 0) (noCoins 0)
  w.get (Blocks.pack w.width ((Tape.tick w.machine)^[w.time xs.length] v).tape (-i : ℤ))

def Writes (f : List Bool → List Bool) :=
  ∃ w : Writer, ∀ xs i, w.output xs i = (f xs)[i]?

variable {Q I : Type} (p : Port Q I)
open scoped Classical

theorem transduce [Fintype Q] [Fintype I] (w t : ℕ → ℕ) (ht : Poly t)
    (f : List Bool → List Bool)
    (run : ∀ xs, ∃ m, m ≤ t xs.length ∧
        Run p p.start (fun _ => []) (input xs (List.ofFn (noCoins (w xs.length)))) m (f xs)) :
    Writes f := by
  let k := Processor.width I
  let e := Processor.code I
  let hk : 0 < k := Processor.positive
  let m := reflect (unit p e hk)
  let eq := Fintype.equivFin (State (Stage Q I k) k)
  have blank : extract p e zero = none := by
    have H : e.get zero = .boundary := by rw [show zero = e.put e.blank from e.zero.symm,e.read]; rfl
    simp only [extract,H]
  refine ⟨⟨_,binary m eq,k,hk,extract p e,blank,_,
    (poly_clock ht).mul (.const (period k))⟩,fun xs i => ?_⟩
  let n := w xs.length
  obtain ⟨r,h,ok⟩ := run xs
  have H := (finished p e hk rfl xs (noCoins n) ok h).2 i
  let v := initial (binary m eq) (load xs 0) (noCoins 0)
  have link : Matches eq v (init m (load xs n) (noCoins n)) := by
    refine ⟨rfl,?_⟩
    funext j a
    exact (unused xs n _).symm
  have stepEq := (simulate_many m eq _ _ link (clock (t xs.length))).2
  change extract p e (Blocks.pack k ((Tape.tick (binary m eq))^[clock (t xs.length) *
    period k] v).tape (-i : ℤ)) = _
  rw [stepEq]
  exact H

open Study003.Stacks in
theorem writer {f : List Bool → List Bool} (hf : Fast f) : Writes f := by
  have impl : Fast (fun x : List Bool × List Bool => f x.1.reverse) :=
    (Fast.first.trans Fast.rev).trans hf
  obtain ⟨o,q,hq,⟨b,hb⟩,h⟩ := impl
  apply transduce (Reader.machine b) Language.coins _
    ((Reader.duration_poly ((Poly.const 5).mul
      (substPoly hq (Poly.id.add Language.poly_coins))))) f
  intro xs
  let ys := List.ofFn (noCoins (Language.coins xs.length))
  obtain ⟨r,lim,ok⟩ := hb (xs.reverse,ys.reverse)
  simp only [(h (xs.reverse,ys.reverse)).1,List.reverse_reverse] at ok
  have H := lim.trans (Nat.mul_le_mul_left _ (h (xs.reverse,ys.reverse)).2.1)
  simp only [szP,szL,List.length_reverse,ys,List.length_ofFn] at H
  refine ⟨_,?_,Reader.load (ys:=ys) List.length_ofFn ok⟩
  dsimp only [Reader.duration]
  gcongr

#print axioms writer

end Study003.Feed
