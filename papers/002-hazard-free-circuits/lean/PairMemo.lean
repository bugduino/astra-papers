import PairDistinct

/-! Course-of-values recursion. At stage k only the first k entries
can be read. An iteration builds the next table from those entries
and one additional value. -/
namespace Hazard.Machine
open Cell

variable {I : Type} {t : Task I} {n : I → ℕ} {f : I → Cell}

theorem Runs.casesOnBit {p : I → Bool} (h : Runs t (fun i => Cell.flag (p i)))
    (y : ∀ {J : Type} {s : Task J} (a : Access s t), (∀ j, p (a j) = true) →
      Runs s (fun j => f (a j)))
    (no : ∀ {J : Type} {s : Task J} (a : Access s t), (∀ j, p (a j) = false) →
      Runs s (fun j => f (a j))) : Runs t f :=
  Runs.split h (y (narrow t (fun i => p i = true)) Subtype.property)
    (no (narrow t (fun i => p i = false)) Subtype.property)

def Earlier (t : Task I) (v : I → ℕ → Cell) (n : I → ℕ) :=
  ∀ ⦃J : Type⦄ ⦃s : Task J⦄ (a : Access s t) (k : J → ℕ),
    Count s k → (∀ j, k j < n (a j)) → Runs s (fun j => v (a j) (k j))

theorem Runs.memo (v : I → ℕ → Cell) (h : Count t n)
    (body : ∀ {J : Type} {s : Task J} (a : Access s t) (k : J → ℕ), Count s k →
      (∀ j, k j ≤ n (a j)) → Earlier s (fun j => v (a j)) k → Runs s (fun j => v (a j) (k j))) :
    Runs t (fun i => v i (n i)) := by
  let row (i : I) (k : ℕ) := array (n:=k) fun j => v i j.val
  have H : Runs t (fun i => row i (n i+1)) := by
    have Z : Runs t (fun i => row i 0) := Runs.empty.cast fun _ => by simp [row,array,line]
    apply Runs.repeat _ row h.succ.read h.succ.bound Z
    intro J s a k hk u r
    have K : Count s k := ⟨u,(h.bound.pull a).mono fun j => Nat.le_of_lt_succ (hk j)⟩
    have P : Earlier s (fun j => v (a j)) k := by
      intro L l d m w le
      exact (r.pull d).atIndex (f:=fun i (x : Fin (k (d i))) => v (a (d i)) x.val)
        (j:=fun i => ⟨m i,le i⟩) w
    have Q := body a k K (fun j => Nat.le_of_lt_succ (hk j)) P
    apply Runs.buildArray (fun i (x : Fin (k i+1)) => v (a i) x.val) K.succ
    intro L l d m w
    apply Runs.casesOnBit (w.lt (K.pull d))
    · intro M t' y le
      exact P (d.comp y) _ (w.pull y) (fun i => of_decide_eq_true (le i))
    · intro M t' y ge
      apply (Q.pull (d.comp y)).cast
      intro i
      have g : ¬ (m (y i)).val < k (d (y i)) := of_decide_eq_false (ge i)
      have e : k (d (y i)) = (m (y i)).val := by have := (m (y i)).isLt; omega
      exact congrArg (v (a (d (y i)))) e
  exact H.atIndex (f:=fun i (j : Fin (n i+1)) => v i j.val) (j:=fun i => Fin.last (n i)) h

#print axioms Runs.memo

end Hazard.Machine
