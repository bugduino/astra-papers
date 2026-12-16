import PairSelect

/-! Dispatch on the two tags of an input instruction. The input
program is valid, so either predecessor fits the input length. -/
namespace Hazard.Machine
open Cell Build Emit Build.Direct

namespace Tag
variable {m : ℕ}

def high : Op (Fin m) → Bool
  | .neg _ | .gate _ _ _ => true
  | _ => false

def low : Op (Fin m) → Bool
  | .inp _ | .gate _ _ _ => true
  | _ => false

theorem con (o : Op (Fin m)) (h : high o = false) (l : low o = false) :
    ∃ b, o = .con b := by cases o <;> simp_all [high,low]

theorem inp (o : Op (Fin m)) (h : high o = false) (l : low o = true) :
    ∃ i, o = .inp i := by cases o <;> simp_all [high,low]

theorem neg (o : Op (Fin m)) (h : high o = true) (l : low o = false) :
    ∃ i, o = .neg i := by cases o <;> simp_all [high,low]

theorem gate (o : Op (Fin m)) (h : high o = true) (l : low o = true) :
    ∃ b i j, o = .gate b i j := by cases o <;> simp_all [high,low]
end Tag

variable {I : Type} {t : Task I} {n : I → ℕ} {f : ∀ i, Fin (n i) → Bool → Write (n i)}
    {o : ∀ i, Op (Fin (n i))} {l : I → List Ids} {m : I → ℕ}

def Literals (t : Task I) (f : ∀ i, Fin (n i) → Bool → Write (n i)) : Prop :=
  ∀ {J : Type} {s : Task J} (a : Access s t) (v : ∀ j, Fin (n (a j))) (b : Bool),
    Runs s (fun j => num (v j).val) → Writes s (fun j => f (a j) (v j) b)

theorem Literals.pull {J : Type} {s : Task J} (h : Literals t f) (a : Access s t) :
    Literals s (fun j => f (a j)) := fun u => h (a.comp u)

theorem Writes.dispatch (H : Literals t f) (v : Runs t (fun i => ins (o i)))
    (u : Runs t (fun i => series ids (l i))) (B : Fits t m) (ok : ∀ i, (o i).readyAt (m i))
    (p : Bool) : Writes t (fun i => setUp (f i) (l i) p (o i)) := by
  have hi : Runs t (fun i => Cell.flag (Tag.high (o i))) :=
    v.fst.cast (fun i => by cases o i <;> rfl)
  have lo : Runs t (fun i => Cell.flag (Tag.low (o i))) :=
    v.snd.fst.cast (fun i => by cases o i <;> rfl)
  apply Writes.branch hi
  · intro J r a e
    apply Writes.branch (lo.pull a)
    · intro K s x w
      let z := a.comp x
      choose b i j E using fun k => Tag.gate (o (z k)) (e (x k)) (w k)
      have V : Runs s (fun k => ins (n:=n (z k)) (.gate (b k) (i k) (j k))) :=
        (v.pull z).cast fun k => by rw [E]
      have M (k) : i k < m (z k) ∧ j k < m (z k) := by
        have := ok (z k)
        rwa [E] at this
      have A : Count s i := ⟨V.snd.snd.snd.fst,(B.pull z).mono (fun k => (M k).1.le)⟩
      have D : Count s j := ⟨V.snd.snd.snd.snd,(B.pull z).mono (fun k => (M k).2.le)⟩
      have T : Runs s (fun k => Cell.flag (b k)) := V.snd.snd.fst
      refine (Writes.binary (n:=fun k => n (z k)) (T.need p) (Writes.take (u.pull z) A p)
        (Writes.take (u.pull z) D p)).cast ?_
      intro k
      change _ = setUp _ _ _ (o (z k))
      rw [E]
      rfl
    · intro K s x w
      let z := a.comp x
      choose i E using fun k => Tag.neg (o (z k)) (e (x k)) (w k)
      have V : Runs s (fun k => ins (n:=n (z k)) (.neg (i k))) :=
        (v.pull z).cast fun k => by rw [E]
      have M (k) : i k < m (z k) := by
        have := ok (z k)
        rwa [E] at this
      have A : Count s i := ⟨V.snd.snd,(B.pull z).mono (fun k => (M k).le)⟩
      refine (Writes.take (n:=fun k => n (z k)) (u.pull z) A (!p)).cast ?_
      intro k
      change _ = setUp _ _ _ (o (z k))
      rw [E]
      rfl
  · intro J r a e
    apply Writes.branch (lo.pull a)
    · intro K s x w
      let z := a.comp x
      choose i E using fun k => Tag.inp (o (z k)) (e (x k)) (w k)
      have V : Runs s (fun k => ins (.inp (i k))) := (v.pull z).cast fun k => by rw [E]
      refine (H z i p V.snd.snd).cast ?_
      intro k
      change _ = setUp _ _ _ (o (z k))
      rw [E]
      rfl
    · intro K s x w
      let z := a.comp x
      choose b E using fun k => Tag.con (o (z k)) (e (x k)) (w k)
      have V : Runs s (fun k => ins (n:=n (z k)) (.con (b k))) :=
        (v.pull z).cast fun k => by rw [E]
      have T : Runs s (fun k => Cell.flag (b k)) := V.snd.snd
      refine (Writes.constant (n:=fun k => n (z k)) (T.need p)).cast ?_
      intro k
      change _ = setUp _ _ _ (o (z k))
      rw [E]
      rfl

#print axioms Writes.dispatch

end Hazard.Machine
