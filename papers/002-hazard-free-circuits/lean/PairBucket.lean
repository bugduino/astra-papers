import PairMenu

/-! Locating the comparison bucket, testing membership of each
candidate and omitting the selected position. -/
namespace Hazard.Machine
open Cell Build Emit Build.Direct Hazard.Fast Recolor

variable {I J : Type} {t : Task I} {s : Task J} {n k : I → ℕ}
    {c : ∀ i, Fin (n i) → Color} {p : ∀ i, Fin (n i)}
    {hash : ∀ i, Bool → Fin (n i) → Fin (k i)}

def Painted (t : Task I) (c : ∀ i, Fin (n i) → Color) :=
  ∀ ⦃J : Type⦄ ⦃r : Task J⦄ (a : Access r t) (v : ∀ j, Fin (n (a j))),
    Runs r (fun j => index (v j)) → Runs r (fun j => shade (c (a j) (v j)))

def Buckets (t : Task I) (hash : ∀ i, Bool → Fin (n i) → Fin (k i)) :=
  ∀ b : Bool, Runs t (fun i => vector index (hash i b))

theorem Runs.switch {b : I → Bool} {A : I → Type} {f : ∀ i, Bool → A i}
    {e : ∀ i, A i → Cell} (q : Runs t (fun i => Cell.flag (b i)))
    (h : ∀ v, Runs t (fun i => e i (f i v))) : Runs t (fun i => e i (f i (b i))) :=
  (Runs.cond q (h true) (h false)).cast fun i => by cases b i <;> rfl

theorem Buckets.atPos (h : Buckets t hash) {b : I → Bool}
    (l : Fits t n) (w : Runs t (fun i => Cell.flag (b i))) (u : Runs t (fun i => index (p i))) :
    Runs t (fun i => index (hash i (b i) (p i))) := by
  have H := w.switch (f:=hash) (e:=fun _ => vector index) h
  exact H.atIndex (f:=fun i j => index (hash i (b i) j)) (j:=p)
    ⟨u,l.mono (fun _ => (p _).isLt.le)⟩

theorem Runs.paintIs {v : I → Color} {b : I → Bool}
    (h : Runs t (fun i => shade (v i))) (q : Runs t (fun i => Cell.flag (b i))) :
    Runs t (fun i => Cell.flag (decide (v i = paint (b i)))) := by
  have U : Runs t (fun i => Cell.flag (decide (v i = .U))) := h.fst
  have A : Runs t (fun i => Cell.flag (decide (v i = .A))) := h.snd
  exact (Runs.cond q A (U.or A).neg).cast fun i => by cases v i <;> cases b i <;> rfl

theorem Painted.rest (h : Painted t c) (u : Buckets t hash) (l : Count t n)
    (b : Fits t k) (v : Runs t (fun i => index (p i))) :
    Runs t (fun i => series index (Build.rest (List.finRange (n i)) (hash i) (c i) (p i))) := by
  let z (i : I) := key (hash i) (c i) (p i)
  have f : Runs t (fun i => Cell.flag (z i).1) := (h (.refl _) p v).snd
  have g : Runs t (fun i => index (z i).2) := u.atPos (p:=p) l.bound f v
  unfold Build.rest
  apply Runs.select _ (Runs.range l) (by simpa using l.bound)
  intro J s a x _ X
  have T := Runs.paintIs (v:=fun j => c (a j) (x j)) (h a x X) (f.pull a)
  have Y := Buckets.atPos (hash:=fun j => hash (a j)) (p:=x) (fun d => (u d).pull a)
    (l.bound.pull a) (f.pull a) X
  have H := Checks.index b a (fun j => hash (a j) (z (a j)).1 (x j))
    (fun j => (z (a j)).2) Y (g.pull a)
  have W := Checks.index l.bound a x (fun j => p (a j)) X (v.pull a)
  exact (T.and (H.and W.neg)).cast fun j => by simp [z,ne_eq]

#print axioms Painted.rest

end Hazard.Machine
