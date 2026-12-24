import FullOnly

noncomputable section
namespace Candidate
open Finset
open scoped Classical

theorem diag_eye {A : Type} [Fintype A] [DecidableEq A] (Y : A × A → ℂ) :
    overlap (Cut.eye A) Y = ∑ a, ‖Y (a,a)‖ := by
  simp [overlap,Fintype.sum_prod_type,Cut.eye,apply_ite norm,ite_mul]

theorem separation_from_diagonal (prior : Goal551Diagonal) : Goal551 := by
  intro A hA
  obtain ⟨c,hc,h₀,H⟩ := prior A hA
  refine ⟨c,hc,h₀,?_⟩
  intro h hh r q R Q G C I T dis sz hadd ht x hx
  have E := @H h hh G C I T dis sz hadd ht (fun _ i j => if i = j then 1 else 0) x hx
  dsimp only at E
  rw [no_action] at E
  have e : mass (Cut.eye (I → Q)) = (q : ℝ)^I.card := by
    rw [Cut.mass_eye,Fintype.card_fun,Fintype.card_coe,Nat.cast_pow,Fintype.card_fin]
  rw [← e]
  apply residual (by positivity)
  apply (pow_le_pow_left₀ (norm_nonneg _) (cross_le _ _) 2).trans
  rw [e]
  rw [diag_eye]
  exact E

theorem distance_from_full (prior : UncompressedAdditive) : Goal551 :=
  separation_from_diagonal (diagonal_from_full prior)

end Candidate
