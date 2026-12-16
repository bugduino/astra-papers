import RegisterCode

/-! Running a component while holding all other registers fixed. -/
namespace Study003.Register
open Sweep
variable {I J K : Type}

def cat {A : Type} (x : I → A) (y : J → A) : I ⊕ J → A := Sum.elim x y

def rename (f : I → J) : Edit I → Edit J
  | .clear => .clear
  | .bit b => .bit b
  | .copy i => .copy (f i)
  | .pop i => .pop (f i)
  | .push b i => .push b (f i)

theorem rename_eq (f : I → J) (x : Stacks J) (d : Edit I) :
    applyEdit x (rename f d) = applyEdit (x ∘ f) d := by cases d <;> rfl

theorem unchanged (x : Stacks I) : act x Edit.copy = x := rfl

namespace Code
variable (p : Code I)

def localize (view : Column J → Column I) (put : (I → Edit I) → (J → Edit J)) : Code J :=
  ⟨p.State,p.fin,p.entry,fun q v => let a := p.run q (view v); (a.1,put a.2)⟩

theorem localize_path (view : Column J → Column I) (put : (I → Edit I) → (J → Edit J))
    (pack : Stacks I → Stacks J) (hv : ∀ x, view (tops (pack x)) = tops x)
    (hp : ∀ x d, act (pack x) (put d) = pack (act x d))
    {s : p.State} {x y : Stacks I} {m : ℕ} (a : p.Path s x m y) :
    (p.localize view put).Path s (pack x) m (pack y) := by
  induction a with
  | stop e =>
    rw [← hp]
    exact Path.stop (by simp [localize,hv,e])
  | @more q x r d t z e _ ih =>
    rw [← hp] at ih
    exact Path.more (by simp [localize,hv,e]) ih

def fst (J : Type) : Code (I ⊕ J) :=
  p.localize (fun v => v ∘ Sum.inl)
    (fun d => cat (rename Sum.inl ∘ d) (Edit.copy ∘ Sum.inr))

def snd (J : Type) : Code (J ⊕ I) :=
  p.localize (fun v => v ∘ Sum.inr)
    (fun d => cat (Edit.copy ∘ Sum.inl) (rename Sum.inr ∘ d))

variable {p} {x y : Stacks I} {m : ℕ}

theorem Runs.fst (a : p.Runs x m y) (z : Stacks J) :
    (p.fst J).Runs (cat x z) m (cat y z) := by
  unfold Code.fst Runs
  refine localize_path _ _ _ (fun b => cat b z) (fun _ => rfl) ?_ a
  intro b d
  funext i
  cases i with
  | inl i => exact rename_eq Sum.inl (cat b z) (d i)
  | inr i => rfl

theorem Runs.snd (a : p.Runs x m y) (z : Stacks J) :
    (p.snd J).Runs (cat z x) m (cat z y) := by
  unfold Code.snd Runs
  refine localize_path _ _ _ (cat z) (fun _ => rfl) ?_ a
  intro b d
  funext i
  cases i with
  | inl i => rfl
  | inr i => exact rename_eq Sum.inr (cat z b) (d i)
end Code

end Study003.Register
