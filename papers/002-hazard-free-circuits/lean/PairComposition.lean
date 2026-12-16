import PairShrink
import HashTree

/-! Composition and disjoint union of tabulated maps. -/
namespace Hazard.Machine
open Cell Build Tables Hash

variable {I J : Type} {t : Task I} {s : Task J} {m n k l w : I → ℕ}

theorem Runs.chain {F : ∀ i, List (Fin (n i) → Fin (m i))}
    {G : ∀ i, List (Fin (m i) → Fin (k i))}
    (N : Count t n) (M : Fits t m)
    (X : Runs t (fun i => maps (F i))) (U : Fits t (fun i => (F i).length))
    (Y : Runs t (fun i => maps (G i))) (V : Fits t (fun i => (G i).length)) :
    Runs t (fun i => maps ((F i ×ˢ G i).map (fun p => p.2 ∘ p.1))) := by
  have H : Runs t (fun i => series (fun p => vector index (p.2 ∘ p.1)) (F i ×ˢ G i)) := by
    apply Runs.cross (e:=fun _ => vector index) (d:=fun _ => vector index) (xs:=F) (ys:=G)
      (fun _ x y => vector index (y ∘ x)) X U Y V
    intro J s a x y _ _ P Q
    apply Runs.buildArray (fun i j => index (y i (x i j))) (N.pull a)
    intro K r b j L
    have Z := (P.pull b).coordinate j L
    exact (Q.pull b).coordinate (fun z => x (b z) (j z))
      ⟨Z,(M.pull (a.comp b)).mono fun i => (x (b i) (j i)).isLt.le⟩
  exact H.cast fun _ => by simp [maps,series,Function.comp_def]

theorem Runs.splice {x : ∀ i, Fin (m i) → Fin (k i)} {y : ∀ i, Fin (m i) → Fin (l i)}
    {p : ∀ i, Fin (m i)} (M : Count t m) (K : Count t k)
    (P : Runs t (fun i => index (p i)))
    (X : Runs t (fun i => vector index (x i))) (Y : Runs t (fun i => vector index (y i))) :
    Runs t (fun i => vector index (Hash.splice (p i) (x i) (y i))) := by
  have T : Count t (fun i => (p i).val) := ⟨P,M.bound.mono fun _ => (p _).isLt.le⟩
  apply Runs.buildArray (fun i j => index (Hash.splice (p i) (x i) (y i) j)) M
  intro J s a j V
  have H := (X.pull a).coordinate j V
  have U := (Y.pull a).coordinate j V
  let val (u : J) (i : ℕ) := num (i+(y (a u) (j u)).val)
  have D : Runs s (fun i => val i (k (a i))) := by
    apply Runs.repeat _ val (K.read.pull a) (K.bound.pull a)
      (U.cast fun _ => by simp [val,index])
    intro L q b i _ _ w
    exact (Runs.empty.both w).cast fun _ => by simp [val,Nat.succ_add]
  apply (Runs.cond (V.lt (T.pull a)) H D).cast
  intro i
  simp only [Hash.splice,Fin.lt_def,index,val,decide_eq_true_eq]
  by_cases le : j i < p (a i)
  · simp [le]
  · simp [le]



def cuts {m k l w : ℕ} (eq : k+l = w)
    (F : List (Fin m → Fin k)) (G : List (Fin m → Fin l)) : List (Fin m → Fin w) :=
  (List.finRange m ×ˢ F ×ˢ G).map fun z i => (Hash.splice z.1 z.2.1 z.2.2 i).cast eq

theorem Runs.cuts {F : ∀ i, List (Fin (m i) → Fin (k i))}
    {G : ∀ i, List (Fin (m i) → Fin (l i))}
    (eq : ∀ i, k i+l i = w i) (M : Count t m) (K : Count t k)
    (X : Runs t (fun i => maps (F i))) (U : Fits t (fun i => (F i).length))
    (Y : Runs t (fun i => maps (G i))) (V : Fits t (fun i => (G i).length)) :
    Runs t (fun i => maps (Machine.cuts (eq i) (F i) (G i))) := by
  let code (i : I) := prod (vector (m:=m i) (index (m:=k i))) (vector (m:=m i) (index (m:=l i)))
  have P : Runs t (fun i => series (code i) (F i ×ˢ G i)) :=
    Runs.cross (e:=fun _ => vector index) (d:=fun _ => vector index) (xs:=F) (ys:=G)
      (fun _ x y => Cell.pair (vector index x) (vector index y)) X U Y V
      (fun _ _ _ _ _ u v => u.both v)
  have H := Runs.cross (fun _ z p => vector index (Hash.splice z p.1 p.2)) (Runs.range M)
    (by simpa using M.bound) P ((U.times V).mono fun _ => (List.length_product _ _).le)
    (fun a z p _ _ u v => Runs.splice (x:=fun i => (p i).1) (y:=fun i => (p i).2) (p:=z)
      (M.pull a) (K.pull a) u v.fst v.snd)
  apply H.cast
  intro i
  simp only [Machine.cuts,maps,series,List.map_map]
  apply congrArg line
  apply List.map_congr_left
  intro z _
  rfl

theorem Runs.fork {F : ∀ i, List (Fin (bins (w i)) → Fin (k i))}
    {G : ∀ i, List (Fin (bins (w i)) → Fin (l i))}
    (eq : ∀ i, k i+l i = w i) (M : Count t m) (K : Count t k)
    (W : Count t w) (hm : ∀ i, 1 < m i) (hw : ∀ i, 0 < w i)
    (X : Runs t (fun i => maps (F i))) (U : Fits t (fun i => (F i).length))
    (Y : Runs t (fun i => maps (G i))) (V : Fits t (fun i => (G i).length)) :
    Runs t (fun i => maps (Costed.branch (m i) (hw i) (hm i) (eq i) (F i) (G i)).out) := by
  have B := W.bins hw
  have L := Runs.cuts eq B K X U Y V
  have Q : Fits t (fun i => (Machine.cuts (eq i) (F i) (G i)).length) :=
    (B.bound.times (U.times V)).mono (by simp [Machine.cuts,List.length_product])
  have D : Fits t (fun i => (Tables.shrink (m i) (w i) (hm i)).val.length) :=
    (M.bound.times ((Fits.const 4).times (W.fixedPow 2).bound)).mono fun i =>
      ((Tables.shrink (m i) (w i) (hm i)).property (hw i)).1
  apply (Runs.chain (F:=fun i => (Tables.shrink (m i) (w i) (hm i)).val)
    (G:=fun i => Machine.cuts (eq i) (F i) (G i))
    M B.bound (Runs.shrink M hm W hw) D L Q).cast
  intro i
  simp only [Costed.branch,Costed.pair_eq,Costed.freeze_eq _ List.mem_finRange]
  rfl

#print axioms Runs.fork

end Hazard.Machine
