import PairFlat

/-! Generating the load profiles without enumerating unrestricted
functions into k+1. The table for one more group needs only the
previous row at each remaining budget. -/
namespace Hazard.Machine
open Cell Build Tables Hash

variable {I J : Type} {t : Task I} {s : Task J} {m n k l w : I → ℕ}

open Packing Costed

theorem rows_mono {k m l a : ℕ} (hm : m ≤ l) (ha : a ≤ k) :
    (Tables.rows k m a).length ≤ (Tables.rows k l k).length := by
  apply le_trans (b:=(Tables.rows k m k).length)
  · apply List.Subperm.length_le
    exact (rows_unique _ _ _).subperm fun x hx => rows_mem _ ((rows_correct _ _ hx).trans ha)
  induction l,hm using Nat.le_induction with
  | base => exact le_rfl
  | succ l _ ih =>
    let f (x : Fin l → Fin (k+1)) : Fin (l+1) → Fin (k+1) := Fin.cons 0 x
    have H : Function.Injective f := by
      intro x y he
      funext i
      simpa [f] using congrFun he i.succ
    have sub : (Tables.rows k l k).map f ⊆ Tables.rows k (l+1) k := by
      intro x hx
      obtain ⟨y,h,rfl⟩ := List.mem_map.mp hx
      apply rows_mem
      rw [Fin.sum_univ_succ]
      simpa [f] using rows_correct _ _ h
    have Z := (((rows_unique _ _ _).map H).subperm sub).length_le
    rw [List.length_map] at Z
    exact ih.trans Z

def profileTable (k m : ℕ) :=
  array (n:=k+1) (fun a => maps (Tables.rows k m a.val))

theorem profile_base (K : Count t k) : Runs t (fun i => profileTable (k i) 0) := by
  apply Runs.buildArray _ K.succ
  intro J s a x _
  apply (Runs.literal (Cell.pair nil nil)).cast
  intro i
  simp [Tables.rows,maps,series,line,vector,array]

theorem profile_step (K : Count t k)
    (bound : ∀ {J : Type} {s : Task J} (a : Access s t) (v : J → ℕ),
      (∀ j, v j ≤ k (a j)) → Fits s (fun j => (Tables.rows (k (a j)) (m (a j)) (v j)).length))
    (h : Runs t (fun i => profileTable (k i) (m i))) :
    Runs t (fun i => profileTable (k i) (m i+1)) := by
  apply Runs.buildArray _ K.succ
  intro J s a r R
  let ls (j : J) := (List.finRange (k (a j)+1)).filter (fun i => i.val ≤ (r j).val)
  have L : Fits s (fun j => (ls j).length) :=
    (K.succ.bound.pull a).mono fun _ => (List.length_filter_le _ _).trans List.length_finRange.le
  have E : Runs s (fun j => series index (ls j)) := by
    apply Runs.select _ (Runs.range (K.succ.pull a)) (by simpa using (K.succ.pull a).bound)
    intro D u y z _ Z
    have M : Count u (fun i => (z i).val) :=
      ⟨Z,(K.bound.pull (a.comp y)).mono fun _ => Nat.le_of_lt_succ (z _).isLt⟩
    exact M.le (R.pull y)
  simp only [Tables.rows]
  apply Runs.flat (d:=fun _ => vector index) _ E L
  intro D u y z _ Z
  let g := a.comp y
  let rem (i : D) := (r (y i)).val - (z i).val
  have le (i) : rem i ≤ k (g i) := (Nat.sub_le _ _).trans (Nat.le_of_lt_succ (r _).isLt)
  have M : Count u (fun i => (z i).val) :=
    ⟨Z,(K.bound.pull g).mono fun _ => Nat.le_of_lt_succ (z _).isLt⟩
  have H := (h.pull g).atIndex
    (f:=fun i (c : Fin (k (g i)+1)) => maps (Tables.rows (k (g i)) (m (g i)) c.val))
    (j:=fun i => ⟨rem i,Nat.lt_succ_of_le (le i)⟩) ((R.pull y).sub M)
  have B := bound g rem le
  refine ⟨?_,B.mono (fun _ => (List.length_map _).le)⟩
  apply Runs.map (e:=fun _ => vector index) (xs:=fun i => Tables.rows (k (g i)) (m (g i)) (rem i)) _ H B
  intro F q d x _ X
  apply ((Z.pull d).both X).cast
  intro i
  simp only [vector,array,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ]
  rfl



def loadsList (k b : ℕ) : List (Profile k b) :=
  (Tables.rows k (k/b+1) k).attach.map fun v => ⟨v.val,rows_correct _ _ v.property⟩

theorem loadsList_all {k b : ℕ} (v : Profile k b) : v ∈ loadsList k b :=
  List.mem_map.mpr ⟨⟨v.val,rows_mem _ v.property⟩,List.mem_attach _ _,rfl⟩

theorem loadsList_length (k b : ℕ) : (loadsList k b).length ≤ 2^(k+(k/b+1)) := by
  simpa [loadsList] using raw_profiles k b

def loadCode {k b : ℕ} (v : Profile k b) := vector index v.val

theorem loads_program {b : I → ℕ} (K : Count t k) (B : Count t b) (hb : ∀ i, 0 < b i)
    (exp : Fits t (fun i => 2^(k i+(k i/b i+1)))) :
    Runs t (fun i => series loadCode (loadsList (k i) (b i))) := by
  have D := (K.div B hb).succ
  have R : Runs t (fun i => profileTable (k i) (k i/b i+1)) := by
    apply Runs.repeat _ (fun i m => profileTable (k i) m) D.read D.bound (profile_base K)
    intro J s a r le _ v
    apply profile_step (m:=r) (K.pull a) _ v
    intro L q y w Z
    exact (exp.pull (a.comp y)).mono fun i =>
      (rows_mono (le (y i)).le (Z i)).trans (raw_profiles _ _)
  have H := R.atIndex (f:=fun i (c : Fin (k i+1)) =>
      maps (Tables.rows (k i) (k i/b i+1) c.val)) (j:=fun i => Fin.last (k i)) K
  have E := Runs.attach (xs:=fun i => Tables.rows (k i) (k i/b i+1) (k i))
    (e:=fun _ => vector index) H
  exact E.cast (fun _ => by simp [series,loadsList,loadCode,Function.comp_def])

#print axioms loads_program

end Hazard.Machine
