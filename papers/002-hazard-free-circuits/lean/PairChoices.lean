import PairJoin

/-! A uniform generator inside a choice loop, and two successive
choice loops for a private exchange. -/
namespace Hazard.Machine
open Cell Build Emit Build.Direct Join

variable {I : Type} {t : Task I} {n : I → ℕ} {A : I → Type}
    {xs : ∀ i, List (A i)} {e : ∀ i, A i → Cell}

theorem Writes.many {f : ∀ i, A i → Write (n i)} (b : Bool)
    (h : Runs t (fun i => series (e i) (xs i))) (len : Fits t (fun i => (xs i).length))
    (each : ∀ {J : Type} {s : Task J} (a : Access s t) (x : ∀ j, A (a j)),
      (∀ j, x j ∈ xs (a j)) → Runs s (fun j => e (a j) (x j)) → Writes s (fun j => f (a j) (x j))) :
    Writes t (fun i => Direct.many b (f i) (xs i)) := by
  have G (i : I) (x : A i) (hx : x ∈ xs i) : Rising (f i x) :=
    (each (atPoint t i) (fun _ => x) (fun _ => hx)
      (Runs.literal (t:=point t i) (e i x))).grows ()
  refine ⟨fun i => rise b _ _ (G i),?_⟩
  intro J r a s u B
  let z (j : J) (l : List (A (a j))) := l.foldl (push (f (a j))) (s j,[])
  let p (j : J) := z j (xs (a j))
  have U : Runs r (fun j => result (series num) (p j)) := by
    apply Runs.forward (fun j l => result (series num) (z j l)) (h.pull a) (len.pull a)
      (u.both Runs.empty)
    intro K q y w x hpre v px
    let d := a.comp y
    have X := each d x (fun k => (hpre k).subset (by simp)) px
    have M := X.here (s:=fun k => (z (y k) (w k)).1) v.fst ((B.pull y).mono fun k => by
      have hh := initial_le b _ _ (G (d k)) _ (hpre k) (s (y k))
      rw [List.foldl_append] at hh
      exact hh)
    exact (M.fst.both (M.snd.both v.snd)).cast fun k => by
      simp only [z,List.foldl_append,List.foldl_cons,List.foldl_nil];rfl
  let init (j : J) := Direct.constant (!b) (p j).1
  let v (j : J) (l : List ℕ) := l.foldl (close b) (init j)
  have E (j : J) : v j (p j).2 = Direct.many b (f (a j)) (xs (a j)) (s j) :=
    equation b _ _ _ []
  have R : Runs r (fun j => result num (v j (p j).2)) := by
    have V : Runs r (fun j => result num (init j)) :=
      (Writes.constant (n:=fun j => n (a j)) (Runs.literal (Cell.flag (!b)))).here
        (s:=fun j => (p j).1) U.fst (B.mono fun _ => before ..)
    have l : Fits r (fun j => (p j).2.length) := (len.pull a).mono fun j => by
      simp [p,z,Join.length]
    apply Runs.forward (xs:=fun j => (p j).2) (e:=fun _ => num)
      (fun j u => result num (v j u)) U.snd l V
    intro K q y w x hp ok X
    have D := Writes.binary (n:=fun k => n (a (y k))) (Runs.literal (Cell.flag b))
      (Writes.use X) (Writes.use (d:=fun k => (v (y k) (w k)).2) ok.snd)
    have H := D.here (s:=fun k => (v (y k) (w k)).1) ok.fst ((B.pull y).mono fun k => by
      have Z := grow (close b) (fun _ _ => Nat.le_succ _) (hp k) (init (y k))
      rw [List.foldl_append] at Z
      rw [← E]
      exact Z)
    exact H.cast fun k => by simp only [v,List.foldl_append,List.foldl_cons,List.foldl_nil];rfl
  exact R.cast fun j => congrArg (result num) (E j)

theorem Writes.exchange {f : ∀ i, A i → A i → Write (n i)}
    (h : Runs t (fun i => series (e i) (xs i))) (len : Fits t (fun i => (xs i).length))
    (each : ∀ {J : Type} {s : Task J} (a : Access s t) (x y : ∀ j, A (a j)),
      (∀ j, x j ∈ xs (a j)) → (∀ j, y j ∈ xs (a j)) →
      Runs s (fun j => e (a j) (x j)) → Runs s (fun j => e (a j) (y j)) →
      Writes s (fun j => f (a j) (x j) (y j))) :
    Writes t (fun i => Direct.both (xs i) (f i)) := by
  apply Writes.many true h len
  intro J s a x hx u
  apply Writes.many false (h.pull a) (len.pull a)
  exact fun d y hy v => each (a.comp d) (fun k => x (d k)) y (fun k => hx (d k)) hy (u.pull d) v

#print axioms Writes.exchange

end Hazard.Machine
