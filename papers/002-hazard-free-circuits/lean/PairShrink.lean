import PairToeplitz

/-! Generating the whole list of compression maps. Both conversions
between labels and binary strings use the actual enumeration. -/
namespace Hazard.Machine
open Cell Build Tables Hash

variable {I J : Type} {t : Task I} {s : Task J} {m n k l w : I → ℕ}

theorem Count.depth (h : Count t m) (hm : ∀ i, 1 < m i) :
    Count t (fun i => Tables.depth (m i)) :=
  (h.sub (Count.const 1)).log fun i => by have := hm i; omega

theorem Count.binDepth (h : Count t w) (hw : ∀ i, 0 < w i) :
    Count t (fun i => Tables.depth (2*(w i)^2)+1) :=
  (((Count.const 2).times (h.fixedPow 2)).depth fun i => by
    have := Nat.pow_pos (n:=2) (hw i); omega).succ

theorem Count.bins (h : Count t w) (hw : ∀ i, 0 < w i) :
    Count t (fun i => Tables.bins (w i)) :=
  (Count.const 2).pow (h.binDepth hw) (fun _ => by decide)
    (((Fits.const 4).times (h.fixedPow 2).bound).mono fun _ => (range_bins (hw _)).2.le)

abbrev maps {m w : ℕ} (l : List (Fin m → Fin w)) := series (vector index) l

theorem Runs.shrink (h : Count t m) (hm : ∀ i, 1 < m i)
    (u : Count t w) (hw : ∀ i, 0 < w i) :
    Runs t (fun i => maps (Tables.shrink (m i) (w i) (hm i)).val) := by
  let a (i : I) := Tables.depth (m i)
  let b (i : I) := Tables.depth (2*w i^2)+1
  let enc (i : I) := Naming.takeFirst (n:=m i) (words (a i+1)) (words_nd _) (by
    rw [words_size]; exact (interval (hm i)).2)
  let dst (i : I) := labels (n:=bins (w i)) (words (b i)) words_all (words_size _).le
  let funs (i : I) (z : Bits (a i+b i)) (j : Fin (m i)) :=
    dst i (Hash.toeplitz (a:=a i) (b:=b i) z (enc i j))
  have A := h.depth hm
  have B := u.binDepth hw
  have small : Fits t (fun i => 2^(a i)) := h.bound.mono fun _ => (interval (hm _)).1.le
  have l := (u.bins hw).bound
  have s : Fits t (fun i => 2^(a i+b i)) :=
    (small.times l).mono fun i => by rw [pow_add]; exact le_rfl
  have P := Runs.bitVector A.succ ((small.times (.const 2)).mono fun i => (pow_succ 2 (a i)).le)
  have D := Runs.bitVector B l
  have R := Runs.bitVector (A.plus B) s
  have H : Runs t (fun i => series (fun z => vector index (funs i z)) (words (a i+b i))) := by
    apply Runs.mapList _ R (s.mono fun i => (words_size _).le)
    intro J r y z _ Z
    apply Runs.buildArray (fun i j => index (funs (y i) (z i) j)) (h.pull y)
    intro K q x j V
    let d := y.comp x
    have Q := (P.pull d).present (fun i => Fin.castLE
      (show m (d i) ≤ (words (a (d i)+1)).length from by
        rw [words_size]; exact (interval (hm _)).2) (j i)) V
    let g (i : K) := Hash.toeplitz (a:=a (d i)) (b:=b (d i)) (z (x i)) (enc (d i) (j i))
    have G : Runs q (fun i => vector bitCell (g i)) :=
      Runs.toeplitz (z:=fun i => z (x i)) (x:=fun i => enc (d i) (j i)) (A.pull d) (B.pull d)
        (Z.pull x) Q
    have F := Checks.pos (x:=g) (e:=fun _ => vector bitCell)
      (Checks.vector (e:=fun _ => bitCell) Checks.bit (B.pull d)) (D.pull d)
      ((l.pull d).mono fun _ => (words_size _).le) G
    exact F.read
  apply H.cast
  intro i
  change _ = maps ((words (a i+b i)).map (funs i))
  simp [maps,series,Function.comp_def]

#print axioms Runs.shrink

end Hazard.Machine
