import FlagClock
import LocalCheck
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16000
variable {α : Type} {Γ : Ctx α}

structure FlagJob where
  l : ℕ
  pos : 0 < l
  w : Bits (5*l+1)
def FlagJob.n (x : FlagJob) := 5*x.l+1
abbrev flagIn := wordCtx FlagJob.n _ FlagJob.w

theorem flagMember : Test flagIn (fun x => word x.w ∈ CNF.flagged x.l) := by
  have s : Small flagIn FlagJob.n := Small.size _
  have n : Fast flagIn FlagJob.n := Fast.arg 0 (fun _ => rfl) s.widths
  have dm : Domain flagIn (fun x => Fin (5*x.l+1)) :=
    ⟨n,s,fun x => Nat.succ_pos _⟩
  have d : Domain flagIn (fun x => Fin x.l) :=
    ⟨((n.sub (.num 1)).div (.num 5)).congr (by intro x; change (5*x.l+1-1)/5 = x.l; omega),
     s.mono (by intro x; change x.l ≤ 5*x.l+1; omega),FlagJob.pos⟩
  have h := flagTime (v:=FlagJob.w) d dm (fun x => le_rfl)
    (Read.ofKey (w:=FlagJob.w) dm (supplied (N:=FlagJob.n) FlagJob.w fun _ => rfl))
  exact h.iff fun x => by simp [CNF.flagged,word_inj.eq_iff]

variable {A B : α → Type} [∀ x, Radix (A x)] [∀ x, Radix (B x)]
  [∀ x, Fintype (A x)] [∀ x, Fintype (B x)]
lemma splitWord (d : Domain Γ A) (s : Domain Γ B) (v : ∀ x, A x ⊕ B x → Bool)
    (h : Fast Γ (fun x => Radix.key _ (v x))) :
    Fast Γ (fun x => Radix.key _ (fun j => v x (.inl j))) ∧
    Fast Γ (fun x => Radix.key _ (fun j => v x (.inr j))) := by
  have ds := d.plus s
  constructor
  · apply d.tabulate _ (.num 2)
    intro β Δ g e j k
    exact Fast.entry (v:=fun y => v (g y)) (i:=fun y => Sum.inl (j y))
      (e.fast h) (k.congr fun y => (keyInl _).symm) (e.fast ds.length) (e.small ds.bound) (.num 2)
  · apply s.tabulate _ (.num 2)
    intro β Δ g e j k
    exact Fast.entry (v:=fun y => v (g y)) (i:=fun y => Sum.inr (j y))
      (e.fast h) (((e.fast d.length).add k).congr fun y => (keyInr _).symm)
      (e.fast ds.length) (e.small ds.bound) (.num 2)

lemma inverseTag {A U : Type} [Fintype A] [Radix A] [Radix U] [Fintype U]
    (nonzero : 0 < Radix.size A) (v : U → Bool) (p : A → Prop) :
    (Radix.key _ v < Radix.size A ∧ p (takeKey _ nonzero (Radix.key _ v))) ↔
      match untags A v with
      | none => False
      | some x => p x := by
  unfold untags
  dsimp only
  by_cases h : ((Radix.enum _) v).val < Fintype.card A
  · rw [dif_pos h]; dsimp only
    have hh : Radix.key _ v < Radix.size A := by rw [rsize]; exact h
    rw [and_iff_right hh]
    have eq : takeKey _ nonzero (Radix.key _ v) = (Radix.enum A).symm ⟨_,h⟩ := by
      apply (Radix.enum A).injective
      rw [Equiv.apply_symm_apply]
      apply Fin.ext
      change Radix.key A (takeKey _ _ _) = Radix.key _ v
      unfold takeKey Radix.key; rw [Equiv.apply_symm_apply]; exact Nat.mod_eq_of_lt hh
    rw [eq]
  · rw [dif_neg h]; dsimp only
    have hh : ¬Radix.key _ v < Radix.size A := by rw [rsize]; exact h
    simp [hh]
#print axioms flagMember

end
end PriceTime
