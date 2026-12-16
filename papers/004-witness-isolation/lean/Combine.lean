import Region

namespace Iso
noncomputable section

variable {I P J X : Type} {m l n : ℕ} {A : Bank X}

theorem any_signals [Fintype I] (f : I → X → Bool) (hf : ∀ i, Sig A n (f i)) :
    Sig A (Fintype.card I*(n+1+1)+1) (fun x => decide (∃ i, f i x = true)) := by
  classical
  have hh := (all_signals (fun i x => !(f i x)) (fun i => (hf i).neg)).neg
  have he : (fun x => decide (∃ i, f i x = true)) =
      (fun x => !(decide (∀ i, (!(f i x)) = true))) := by
    funext x
    simp [← decide_not]
  rw [he]; exact hh

def group (u : Fin m → V P) : V (Fin m × P) := fun j => u j.1 j.2
def entry (p : V (Fin m × P)) (i : Fin m) : V P := fun j => p (i,j)

variable (h : V P × V J → Bool) (R : Fin m → Fin l → Row I)
instance dec_accepts (a : Fin l → Row I) (x : V I) : Decidable (accepts a x) := by unfold accepts; infer_instance

def merged (p : V (Fin m × P) × V (I ⊕ J)) : Bool :=
  decide (∃ i, accepts (R i) (fstPart p.2) ∧ h (entry p.1 i,sndPart p.2) = true)

theorem merged_iff (u : Fin m → V P) (z : V (I ⊕ J)) :
    solution (merged h R) (group u) z ↔
      ∃ i, accepts (R i) (fstPart z) ∧ solution h (u i) (sndPart z) :=
  by
    unfold solution merged
    rw [decide_eq_true_eq]; rfl

theorem single_source (u : Fin m → V P) (i : Fin m) (w : V J)
    (hi : ∀ x, solution h (u i) x ↔ x = w)
    (hn : ∀ j, j ≠ i → ∀ x, ¬ solution h (u j) x) :
    solution (merged h R) (group u) = restricted (R i) w := by
  funext z; apply propext
  rw [merged_iff]
  constructor
  · rintro ⟨j,hj,hx⟩
    by_cases he : j = i
    · subst j; exact ⟨hj, (hi _).mp hx⟩
    · exact (hn j he _ hx).elim
  · exact fun hz => ⟨i,hz.1,(hi _).mpr hz.2⟩


def mergeCost (m l d n : ℕ) := m*(l*(d*2+1+1)+n+1+1+1)+1

theorem merge_net [Fintype I] [DecidableEq I] (hh : Sig (reads P J) n h) :
    Sig (reads (Fin m × P) (I ⊕ J)) (mergeCost m l (Fintype.card I) n) (merged h R) := by
  let B := reads (Fin m × P) (I ⊕ J)
  let Y := V (Fin m × P) × V (I ⊕ J)
  have old (i : Fin m) : Sig B n (fun p : Y => h (entry p.1 i,sndPart p.2)) := by
    apply Sig.subst hh (fun p : Y => (entry p.1 i,sndPart p.2))
    rintro _ (⟨j,rfl⟩|⟨j,rfl⟩)
    · exact .inl (.inl ⟨(i,j),rfl⟩)
    · exact .inl (.inr ⟨.inr j,rfl⟩)
  have tag (i : Fin m) : Sig B (l*(Fintype.card I*2+1+1))
      (fun p : Y => decide (accepts (R i) (fstPart p.2))) := by
    have row (j : Fin l) : Sig B (Fintype.card I*2+1)
        (fun p : Y => !((R i j).val (fstPart p.2))) :=
      (dot_fixed (R i j) (fun p : Y => fstPart p.2)
        (m:=0) (A:=B) (fun k => wire (.inr ⟨.inl k,rfl⟩))).neg
    have hq := all_signals _ row
    simpa [accepts] using hq
  have net := any_signals _ (fun i => (tag i).two (old i) and)
  simpa only [Bool.and_eq_true,decide_eq_true_eq,Fintype.card_fin,mergeCost,merged] using net

abbrev Tape := (s : ℕ) → V (Fin s)

def tapes : ℕ → D Tape
  | 0 => D.point (fun _ _ => false)
  | n+1 => (tapes n).bind fun u =>
    (D.avg (V (Fin n))).map (fun v => Function.update u n v)

theorem tape_law (b s : ℕ) (hs : s < b) (f : V (Fin s) → ℝ) :
    (tapes b).E (fun u => f (u s)) = (D.avg _).E f := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [tapes]
    by_cases he : s = b
    · subst s; simp [D.const]
    · simp only [D.eval_bind,D.eval_map,Function.update_of_ne he,D.const]
      exact ih (by omega)
end
end Iso
