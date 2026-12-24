import Models
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {R A : Type} [Fintype R] [DecidableEq R]

theorem PerCut.enlarge {c d : Finset R → ℕ} (h : ∀ S, c S ≤ d S)
    {x : ArrayOn R A} (g : PerCut c x) : PerCut d x := by
  obtain ⟨p,hp,E⟩ := g
  let f (S : Finset R) := Fin.castLEEmb (h S)
  let v (S : Finset R) := Function.extend (f S) (p S) 0
  have H (S) (i : Fin (c S)) : v S (f S i) = p S i :=
    (f S).injective.extend_apply _ _ _
  have Z (S) (i : Fin (d S)) (hi : i ∉ univ.image (f S)) : v S i = 0 := by
    have ne : ¬∃ j, f S j = i := fun ⟨j,hj⟩ => hi (mem_image.mpr ⟨_,mem_univ j,hj⟩)
    simp [v,Function.extend_apply' _ _ _ ne]
  refine ⟨v,?_,?_⟩
  · intro S i
    by_cases b : i ∈ univ.image (f S)
    · obtain ⟨j,_,rfl⟩ := mem_image.mp b
      rw [H]
      exact hp S j
    rw [Z S i b]
    exact ⟨0,0,fun _ => by simp⟩
  · intro a
    rw [E]
    apply sum_congr rfl
    intro S _
    trans ∑ i ∈ univ.image (f S), v S i a
    · rw [sum_image (f S).injective.injOn]
      simp_rw [H]
    · exact sum_subset (subset_univ _) fun i _ hi => by rw [Z S i hi]; rfl

end Candidate
