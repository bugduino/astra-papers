import MoveLetter
import Mathlib.Data.Fintype.Perm
noncomputable section
namespace Candidate
open Finset LetterChange
open scoped Classical
variable {R A V : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A] [AddCommGroup A] {r : ℕ}

namespace Switch
variable {M : LinearHalf R A r} {Tag : Type} (P : Switch M Tag)

def events (x y : R → A) : Finset (Scramble R A) :=
  univ.filter (fun π => P.Clash (twist π x) (twist π y))

def overhead (R Tag : Type) [Fintype R] [DecidableEq R] [Fintype Tag] :=
  Fintype.card (R → Bool) * (Fintype.card Tag * Fintype.card Tag)

/-- Count bad relabelings by recording a changed relabeling, one flag
per row, and two local names. Their decoded difference is the shift.
No factor in this encoding depends on the number of copies. -/
theorem count [Fintype Tag] [Fintype V] (x y : R → A) (u : V → R → A)
    (hu : Function.Injective u) (mem : ∀ i, u i ∈ M.words)
    (zero : ∀ j i, x i = y i → u j i = 0) :
    (P.events x y).card * Fintype.card V ≤ Fintype.card (Scramble R A) * overhead R Tag := by
  let B := ↥(P.events x y) × V
  let W := Scramble R A × ((R → Bool) × (Tag × Tag))
  let record (a : B) (t₁ t₂ : Tag) : W :=
    (alter x y (u a.2) a.1.val,flags x y (u a.2) a.1.val,t₁,t₂)
  let diff (b : W) :=
    P.decode (readBack x y b.1 b.2.1) b.2.2.2 - P.decode (twist b.1 x) b.2.2.1
  have E (a : B) : ∃ t₁ t₂, diff (record a t₁ t₂) = u a.2 := by
    obtain ⟨z,hz,hx,hy⟩ := (mem_filter.mp a.1.property).2
    have H := P.translate _ _ _ (mem a.2) hy
    obtain ⟨t₁,e₁⟩ := P.cover _ _ hz hx
    obtain ⟨t₂,e₂⟩ := P.cover _ _ (M.add hz (mem a.2)) H
    refine ⟨t₁,t₂,?_⟩
    simp only [diff,record,second_word,first_word _ _ _ _ (zero a.2),e₁,e₂,add_sub_cancel_left]
  choose t₁ t₂ ht using E
  let f (a : B) := record a (t₁ a) (t₂ a)
  have rev (a : B) :
      original y (diff (f a)) (f a).1 (f a).2.1 = a.1.val := by
    rw [show diff (f a) = u a.2 from ht a]
    exact original_word _ _ _ _
  have inj : Function.Injective f := by
    intro a b h
    apply Prod.ext
    · exact Subtype.ext (by rw [← rev a,← rev b,h])
    · apply hu
      exact (ht a).symm.trans ((congrArg diff h).trans (ht b))
  have C := Fintype.card_le_of_injective f inj
  simpa only [B,W,overhead,Fintype.card_prod,Fintype.card_coe] using C

end Switch
end Candidate
