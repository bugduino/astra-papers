import PairPolynomial

/-! Composition of the polynomial evaluation and Toeplitz layers
with the balanced tree. This includes every map of each family. -/
namespace Hazard.Machine
open Cell Build Tables Hash

variable {I J : Type} {t : Task I} {s : Task J} {m n k l w : I → ℕ}

open BinaryField

theorem initial_maps {q : I → Modulus} (Q : FieldData t q) (L : Count t l) (W : Count t w)
    (N : Count t n) (lp : ∀ i, 0 < l i) (wp : ∀ i, 0 < w i)
    (room : ∀ i, n i ≤ 2^l i) (lo : ∀ i, w i^2*l i < Fintype.card (Elem (q i)))
    (hi : ∀ i, Fintype.card (Elem (q i)) ≤ 2*(w i^2*l i)) :
    Runs t (fun i => maps (Tables.initial (l i) (w i) (n i) (lp i) (wp i) (room i)
      (Elem (q i)) (Elem.entries (q i)) (List.nodup_dedup _) Elem.mem_entries (lo i) (hi i)).val) := by
  let xs (i : I) := Elem.entries (q i)
  have size := Q.entries.length Q.len
  have large (i : I) : 1 < (xs i).length := by
    rw [full_length (l:=xs i) (List.nodup_dedup _) Elem.mem_entries]
    exact lt_of_le_of_lt (Nat.mul_pos (Nat.pow_pos (wp i)) (lp i)) (lo i)
  let F (i : I) := (Tables.shrink (xs i).length (w i) (large i)).val
  have R := Runs.shrink size large W wp
  have B : Fits t (fun i => (F i).length) :=
    (Q.len.times ((Fits.const 4).times (W.fixedPow 2).bound)).mono fun i =>
      ((Tables.shrink (xs i).length (w i) (large i)).property (wp i)).1
  let idx (i : I) := labels (xs i) Elem.mem_entries le_rfl
  let g (i : I) (z : Elem (q i)) (f : Fin (xs i).length → Fin (bins (w i))) (j : Fin (n i)) :=
    f (idx i (Tables.evaluate z j (l i)))
  have H : Runs t (fun i => series (fun p => vector index (g i p.1 p.2)) (xs i ×ˢ F i)) := by
    apply Runs.cross (ys:=F) (d:=fun _ => vector index)
      (fun i z f => vector index (g i z f)) Q.entries Q.len R B
    intro J s a z f _ _ Z V
    apply Runs.buildArray (fun i j => index (g (a i) (z i) (f i) j)) (N.pull a)
    intro K r b j T
    let d := a.comp b
    have X := (Q.pull d).evaluate (x:=j) (L.pull d) (Z.pull b) T
    have P := Checks.pos (x:=fun i => Tables.evaluate (z (b i)) (j i) (l (d i)))
      (Q.pull d).equal (Q.entries.pull d) (Q.len.pull d) X
    exact (V.pull b).coordinate (fun i => idx (d i) (Tables.evaluate (z (b i)) (j i) (l (d i)))) P
  apply H.cast
  intro i
  change _ = maps ((xs i ×ˢ F i).map (fun p => g i p.1 p.2))
  simp [maps,series,Function.comp_def]

private theorem sameValue {T : Type} {p q : T → Prop} (e : p = q)
    (h : Subtype p = Subtype q) (z : Subtype p) : (cast h z).val = z.val := by
  subst q
  rfl

theorem family_maps (L : Count t l) (W : Count t w) (N : Count t n)
    (lp : ∀ i, 0 < l i) (wp : ∀ i, 0 < w i) (room : ∀ i, n i ≤ 2^l i)
    (exp : Fits t (fun i => 2^(32*w i))) :
    Runs t (fun i => maps (Tables.family (n i) (w i) (l i) (lp i) (wp i) (room i)).val) := by
  let u (i : I) := w i^2*l i
  have up (i : I) : 0 < u i := Nat.mul_pos (Nat.pow_pos (wp i)) (lp i)
  have Q := FieldData.construct (n:=u) ((W.fixedPow 2).times L) up
  let F (i : I) := Tables.initial (l i) (w i) (n i) (lp i) (wp i) (room i)
    (Elem (Elem.modulus (u i))) (Elem.entries _) (List.nodup_dedup _) Elem.mem_entries
    (Elem.dimension _ (up i)).1 (Elem.dimension _ (up i)).2
  have X : Runs t (fun i => maps (F i).val) :=
    initial_maps Q L W N lp wp room (fun i => (Elem.dimension _ (up i)).1)
      (fun i => (Elem.dimension _ (up i)).2)
  have right (i) : bins (w i) ≤ 36*w i^2 :=
    (range_bins (wp i)).2.le.trans (Nat.mul_le_mul_right _ (by decide))
  let G (i : I) := square (w i) (bins (w i)) (wp i) (right i)
  have B := W.bins wp
  have Y := Square.get (Square.build W exp) wp B right
  have M := (W.fixedPow 2).bound
  have q := (Count.const 2).times ((W.fixedPow 2).times L)
  have A : Fits t (fun i => (F i).val.length) :=
    ((q.fixedPow 2).bound.times ((Fits.const 4).times M)).mono (fun i => (F i).property.1)
  have D : Fits t (fun i => (G i).val.length) :=
    exp.mono fun i => Square.length _ _
  have H := Runs.chain (F:=fun i => (F i).val) (G:=fun i => (G i).val) N B.bound X A Y D
  apply H.cast
  intro i
  unfold Tables.family
  simp only [eq_mpr_eq_cast]
  rw [sameValue (by simp only [pow_mul])]
  rfl

#print axioms family_maps

end Hazard.Machine
