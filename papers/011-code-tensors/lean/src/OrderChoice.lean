import ProjectionOrder
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Prod.Lex
noncomputable section
namespace Candidate.ATG
open Finset
open scoped Classical

variable {I : Type} [Fintype I]

def key (u : I → ℝ) (i : I) := toLex (-u i,Fintype.equivFin I i)

theorem key_inj (u : I → ℝ) : Function.Injective (key u) := by
  intro i j h
  exact (Fintype.equivFin I).injective (congrArg (fun p => (ofLex p).2) h)

def number (u : I → ℝ) (i : I) := (univ.filter fun j => key u j < key u i).card

theorem number_lt (u : I → ℝ) (i j : I) (h : key u i < key u j) :
    number u i < number u j := by
  apply card_lt_card
  constructor
  · intro l hl
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hl).2.trans h⟩
  intro he
  exact (lt_irrefl (key u i)) (mem_filter.mp (he (mem_filter.mpr ⟨mem_univ i,h⟩))).2

def order (u : I → ℝ) : I ↪ ℕ where
  toFun := number u
  inj' := by
    intro i j e
    rcases lt_trichotomy (key u i) (key u j) with h|h|h
    · exact (ne_of_lt (number_lt u i j h) e).elim
    · exact key_inj u h
    · exact (ne_of_lt (number_lt u j i h) e.symm).elim

theorem sorts (u : I → ℝ) : Descends (order u) u := by
  intro i j h
  by_contra! e
  have E : key u j < key u i := Prod.Lex.left _ _ (neg_lt_neg e)
  exact (not_lt.mpr h.le) (number_lt u j i E)
end Candidate.ATG
