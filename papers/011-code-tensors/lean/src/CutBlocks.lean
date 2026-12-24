import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Abel
noncomputable section
namespace Candidate.ATG
open Finset
open scoped Classical
variable {X Y Z : Type} [Fintype Z] [AddCommGroup Z] [AddCommGroup X] [AddCommGroup Y]
  (l : Z →+ X) (r : Z →+ Y)

/-- Nonempty rows indexed by a codeword, before translation. -/
def columns (z : Z) := (univ.filter fun t => l t = l z).image r

def states := univ.image (columns l r)

theorem in_columns (z : Z) (y : Y) :
    y ∈ columns l r z ↔ ∃ t, l t = l z ∧ r t = y := by
  simp [columns]

theorem own (z : Z) : r z ∈ columns l r z :=
  (in_columns l r z _).mpr ⟨z,rfl,rfl⟩

theorem overlap {z t : Z} {y : Y} (hz : y ∈ columns l r z) (ht : y ∈ columns l r t) :
    columns l r z = columns l r t := by
  have E (a b : Z) (ha : y ∈ columns l r a) (hb : y ∈ columns l r b) :
      columns l r a ⊆ columns l r b := by
    obtain ⟨u,hu,eu⟩ := (in_columns l r _ _).mp ha
    obtain ⟨v,hv,ev⟩ := (in_columns l r _ _).mp hb
    intro w hw
    obtain ⟨s,hs,es⟩ := (in_columns l r _ _).mp hw
    exact (in_columns l r _ _).mpr ⟨s-u+v, by simp [hs,hu,hv],by simp [es,eu,ev]⟩
  exact Subset.antisymm (E z t hz ht) (E t z ht hz)

theorem columns_shift (z : Z) :
    columns l r z = (columns l r 0).image (fun y => y + r z) := by
  ext y
  rw [mem_image,in_columns]
  constructor
  · rintro ⟨t,h,rfl⟩
    exact ⟨r (t-z),(in_columns l r _ _).mpr ⟨t-z,by simp [h],rfl⟩,by simp⟩
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨t,ht,rfl⟩ := (in_columns l r _ _).mp hu
    exact ⟨t+z,by simp [ht],by simp⟩

theorem columns_card (z : Z) :
    (columns l r z).card = (columns l r 0).card := by
  rw [columns_shift l r z,card_image_of_injective _ (fun _ _ h => add_right_cancel h)]

theorem rep (B : ↥(states l r)) : ∃ z, columns l r z = B.val := by
  obtain ⟨z,_,e⟩ := mem_image.mp B.property
  exact ⟨z,e⟩

theorem separated (B C : ↥(states l r)) (y : Y) (hb : y ∈ B.val) (hc : y ∈ C.val) : B = C := by
  obtain ⟨z,hz⟩ := rep l r B
  obtain ⟨t,ht⟩ := rep l r C
  rw [← hz] at hb
  rw [← ht] at hc
  exact Subtype.ext (hz.symm.trans ((overlap l r hb hc).trans ht))

end Candidate.ATG
