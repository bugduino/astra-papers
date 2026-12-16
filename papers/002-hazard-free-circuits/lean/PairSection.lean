import PairStage

/-! Running a whole section of the construction from its palette,
the two hash maps, a partition and the menu procedures. -/
namespace Hazard.Machine
open Cell Build Emit Build.Direct Hazard.Fast Recolor

variable {I J : Type} {t : Task I} {s : Task J} {n k m : I → ℕ} {C U V : I → Type}
    {e : ∀ i, C i → Cell} {u : ∀ i, U i → Cell} {v : ∀ i, V i → Cell}
    {p : ∀ i, Plan (Fin (n i)) (C i) (U i) (V i)}
    {hash : ∀ i, Bool → Fin (n i) → Fin (k i)} {block : ∀ i, Fin (n i) → Fin (m i)}
    {x : ∀ i, Key (Fin (m i)) (C i) (k i)} {pos : ∀ i, Fin (n i)}
    {prev : ∀ i, Key (Fin (m i)) (C i) (k i) → Write (n i)}

variable [∀ i, DecidableEq (C i)] {cs : ∀ i, List (C i)} {src : ∀ i, Bank (n i)}

omit [∀ i, DecidableEq (C i)] in
theorem Runs.states (z : ∀ i, C i) (h : Count t k) (w : Count t m)
    (colors : Runs t (fun i => series (e i) (cs i))) (len : Fits t (fun i => (cs i).length))
    (pos : ∀ i, 0 < (cs i).length) (size : Fits t (fun i => (cs i).length^(m i))) :
    Runs t (fun i => series (state (e i)) (Build.states (cs i) (z i) (m i) (k i))) := by
  have P := Runs.vectors z (.range w) (by simpa using w.bound) colors len pos
    (fun _ => List.nodup_finRange _) (by simpa using size)
  have Q := Runs.vectors (xs:=fun _ => [false,true]) (ys:=fun i => List.finRange (k i+1))
    (fun _ => 0) bools (Fits.const 2) (.range h.succ) (by simpa using h.succ.bound)
    (by simp) (fun _ => (by decide : [false,true].Nodup))
    (by simpa [sq] using h.succ.bound.times h.succ.bound)
  let a (i : I) (p : Fin (m i) → C i) := series (fun j => e i (p j)) (List.finRange (m i))
  let b (i : I) (p : Bool → Fin (k i+1)) := series (fun j => num (p j).val) [false,true]
  apply Runs.cross (e:=a) (d:=b)
    (xs:=fun i => functions (cs i) (z i) (List.finRange (m i)))
    (ys:=fun i => functions (List.finRange (k i+1)) 0 [false,true])
    (fun i x y => state (e i) (x,y))
    P (by simpa only [functions_length,List.length_finRange] using size)
    Q (by simpa [functions_length,sq] using h.succ.bound.times h.succ.bound)
  intro J s d x y _ _ u v
  have R : Runs s (fun j => vector (e (d j)) (x j)) :=
    u.cast (fun _ => by simp only [a,vector,array,List.ofFn_eq_map,series])
  exact R.both (v.fst.both v.snd.fst)

theorem Frame.sectionCode (h : Frame t p hash block e u v) (srcOK : Source t src)
    (eq : Checks t e) (colors : Runs t (fun i => series (e i) (cs i)))
    (len : Fits t (fun i => (cs i).length)) (pos : ∀ i, 0 < (cs i).length)
    (size : Fits t (fun i => (cs i).length^(m i))) (exp : Fits t (fun i => 2^(2*k i))) :
    Writes t (fun i => Direct.sectionCode (p i) (src i) (List.finRange (n i)) (Build.reports (k i))
      (Build.states (cs i) (p i).start (m i) (k i)) (hash i) (block i)) := by
  have S := Runs.states (fun i => (p i).start) h.colors h.parts colors len pos size
  have L : Fits t (fun i => (Build.states (cs i) (p i).start (m i) (k i)).length) := by
    apply (size.times (h.colors.succ.bound.times h.colors.succ.bound)).mono
    simp [Build.states,List.length_product,functions_length,sq]
  have z : Runs t (fun i => state (e i) (Build.initial (p i) (Fin (m i)) (k i))) := by
    have r := Runs.buildArray (fun i (_ : Fin (m i)) => e i (p i).start) h.parts
      (fun a _ _ => h.menu.start.pull a)
    exact r.both (h.colors.read.both h.colors.read)
  apply Layer.root (e:=fun i => keyCode (m:=m i) (k:=k i) (e i))
    (xs:=fun i => Build.states (cs i) (p i).start (m i) (k i))
    (act:=fun i => roundAt (p i) (src i) (List.finRange (n i))
      (Build.reports (k i)) (hash i) (block i))
    (h.layer srcOK (Runs.reports h.colors exp) (exp.mono fun _ => reports_size _))
    (Checks.state (e:=e) eq h.parts h.colors.bound) S L
    (((Count.const 2).times h.colors).succ) z

#print axioms Frame.sectionCode

end Hazard.Machine
