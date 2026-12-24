import LayoutCost
import Level539
noncomputable section
namespace Candidate
open Finset Mask
open scoped Classical ComplexConjugate
variable {R A : Type} [Fintype R] [DecidableEq R] {I : Finset R} {n r : ℕ}

def depends {L : Type} (S : Finset L) (s : Fin n → Prop)
    (u : Input A (L → A) n) :=
  ∀ y y' b b', readRows S y = readRows S y' →
    (∀ i, s i → b i = b' i) → u y b = u y' b'

namespace Layout
variable (F : Layout I n r)
def asInput (x : ArrayOn ↥Iᶜ A) : Input A (↥F.L → A) n :=
  fun y b => F.splitArray x (y,b)

def leftSite (i : ↥F.L) := (F.mov i).val
def rightSite (i : Fin n) := (F.aux i).val
def moving (S : Finset ↥Iᶜ) := univ.filter (fun i => F.leftSite i ∈ S)
def rightSet (S : Finset ↥Iᶜ) (i : Fin n) := F.rightSite i ∈ S

theorem moving_compl (S : Finset ↥Iᶜ) : F.moving Sᶜ = (F.moving S)ᶜ := by
  ext i; simp [moving]

theorem site_split (i : ↥Iᶜ) : (∃ j, F.leftSite j = i) ∨ ∃ j, F.rightSite j = i := by
  by_cases h : i ∈ F.D
  · exact Or.inr ⟨F.aux.symm ⟨i,h⟩,by simp [rightSite]⟩
  · exact Or.inl ⟨F.mov.symm ⟨i,mem_compl.mpr h⟩,by simp [leftSite]⟩

theorem left_read (y : ↥F.L → A) (b : Fin n → A) (i : ↥F.L) :
    F.pairs.symm (y,b) (F.leftSite i) = y i :=
  congrFun (congrArg Prod.fst (F.pairs.apply_symm_apply (y,b))) i

theorem right_read (y : ↥F.L → A) (b : Fin n → A) (i : Fin n) :
    F.pairs.symm (y,b) (F.rightSite i) = b i :=
  congrFun (congrArg Prod.snd (F.pairs.apply_symm_apply (y,b))) i

theorem dependent (S : Finset ↥Iᶜ) (u : ArrayOn ↥S A) :
    depends (F.moving S) (F.rightSet S) (F.asInput (fun x => u (readRows S x))) := by
  intro y y' b b' h e
  apply congrArg u
  funext i
  change F.pairs.symm (y,b) i.val = F.pairs.symm (y',b') i.val
  rcases F.site_split i.val with ⟨j,hj⟩|⟨j,hj⟩
  · rw [← hj,F.left_read,F.left_read]
    exact congrFun h ⟨j,mem_filter.mpr ⟨mem_univ _,hj.symm ▸ i.property⟩⟩
  · rw [← hj,F.right_read,F.right_read]
    exact e j (show F.rightSite j ∈ S from hj.symm ▸ i.property)

theorem active_right (S : Finset ↥Iᶜ) (ne : S.Nonempty) (no : ¬ (F.moving S).Nonempty) :
    ∃ i, F.rightSet S i := by
  obtain ⟨i,hi⟩ := ne
  rcases F.site_split i with ⟨j,rfl⟩|⟨j,rfl⟩
  · exact (no ⟨j,mem_filter.mpr ⟨mem_univ _,hi⟩⟩).elim
  · exact ⟨j,hi⟩
end Layout
end Candidate
