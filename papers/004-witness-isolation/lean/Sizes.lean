import Margins
import FromUnique

namespace Iso
noncomputable section
open Ret
theorem poly_step : Poly stepCost := by
  let i := Poly.input
  let c := Poly.const
  have e : Poly evalCost := i.times (c 2)
  have f : Poly testCost := i.times (e.plus (c 2))
  have a := (f.plus f).plus (c 1)
  have s : Poly scanCost := i.times ((a.plus a).plus (c 4))
  have m : Poly moveCost := i.times (s.plus (c 2))
  have b : Poly checkCost := i.times (m.plus (c 2))
  have u : Poly statusCost := (((f.plus (c 1)).plus (b.plus (c 1))).plus (c 1)).plus (c 1)
  have v : Poly fixCost :=
    (((f.plus f).plus ((((e.plus e).plus (c 1)).plus m).plus (c 1))).plus e).plus (c 4)
  exact u.plus ((i.times (i.plus (c 1))).times ((v.plus v).plus (c 1)))

theorem poly_last : Poly lastCost := by
  let i := Poly.input
  let a := Poly.const 1
  have e : Poly evalCost := i.times (Poly.const 2)
  exact (i.times ((i.times (((e.plus e).plus a).plus a)).plus a)).plus a

theorem poly_local {N b l q : ℕ → ℕ} (hN : Poly N) (hb : Poly b) (hl : Poly l) (hq : Poly q) :
    Poly (fun n => localCost (N n) (b n) (l n) (q n)) :=
  hb.plus (((hb.plus (hl.plus hq)).times (poly_step.comp hN)).plus (poly_last.comp hN))

theorem local_mono {n N b l q L : ℕ} (hn : n ≤ N) (hq : q ≤ L) :
    localCost n b l q ≤ localCost N b l L :=
  Nat.add_le_add_left (Nat.add_le_add
    (Nat.mul_le_mul (Nat.add_le_add_left (Nat.add_le_add_left hq _) _) (poly_step.mono hn))
    (poly_last.mono hn)) _

def width (k n₀ L : ℕ) := k*(3*k+L+n₀+1)
def ambient (k n₀ L : ℕ) := 3*k+width k n₀ L
def arity (k n₀ L : ℕ) := ambient k n₀ L + L
def depth (k n₀ L : ℕ) := 2*k+width k n₀ L
def batch (k n₀ L : ℕ) := samples k (width k n₀ L) (arity k n₀ L)
def size (k n₀ L : ℕ) :=
  batch k n₀ L * L + arity k n₀ L +
  mergeCost (batch k n₀ L) (depth k n₀ L) (ambient k n₀ L) L
def rounds (k n₀ L : ℕ) :=
  (L+L+1)*((testScale k (width k n₀ L) (arity k n₀ L))*
    (testScale k (width k n₀ L) (arity k n₀ L)))
def overhead (p : ℕ → ℕ) (k n₀ L : ℕ) :=
  countCost (rounds k n₀ L)
    (localCost (arity k n₀ L) (p (size k n₀ L)) (depth k n₀ L) L)

theorem poly_overhead {p : ℕ → ℕ} (hp : Poly p) (k n₀ : ℕ) :
    Poly (overhead p k n₀) := by
  let i := Poly.input
  let c := Poly.const
  let a := c 1
  have w : Poly (width k n₀) := (c k).times ((((c (3*k)).plus i).plus (c n₀)).plus a)
  have d : Poly (ambient k n₀) := (c (3*k)).plus w
  have n : Poly (arity k n₀) := d.plus i
  have l : Poly (depth k n₀) := (c (2*k)).plus w
  have b : Poly (fun L => bits (arity k n₀ L)) := a.plus (n.times (n.plus a))
  have g := (c k).times w
  have m : Poly (batch k n₀) := (b.plus a).times (g.times g)
  have f := (l.times (((d.times (c 2)).plus a).plus a)).plus i
  have s : Poly (size k n₀) :=
    ((m.times i).plus n).plus ((m.times (((f.plus a).plus a).plus a)).plus a)
  have z := g.times m
  have t : Poly (rounds k n₀) := ((i.plus i).plus a).times (z.times z)
  have u := poly_local n (hp.comp s) l i
  exact (t.times (t.plus a)).times ((u.plus u).plus (c 4))

end
end Iso
