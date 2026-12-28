import FragCoreMix

/-! Conditional law for the original nested experiment. The same
mixture approximates every event of the larger mask. -/
noncomputable section
namespace Frag.Mixture
open Sparse Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V]
  {p t N δ τ σ W ε : ℝ} {u : ℕ}

def conditional (p t : ℝ) (A : Finset (Finset V)) (G : Finset V → ℝ) :=
  (∑ U, ber t U * thin (p/t) U (fun x => if x ∈ A then G U else 0)) /
    (∑ U, ber t U * thin (p/t) U (ind (· ∈ A)))

def Close (p t ε : ℝ) (A : Finset (Finset V)) (u : ℕ) :=
  ∃ P : Law (Core V u), ∀ G : Finset V → ℝ, (∀ x, 0 ≤ G x ∧ G x ≤ 1) →
    |conditional p t A G - sample t P G| ≤ ε

lemma channel (ht : 0 < t) (ht' : t < 1) (hp : 0 < p) (hpt : p < t)
    (A : Finset (Finset V)) (G : Finset V → ℝ) :
    conditional p t A G = test p (remain t (p/t)) A G / size p A := by
  have h := div_pos hp ht
  have h' := (div_lt_one ht).mpr hpt
  have he : t*(p/t) = p := mul_div_cancel₀ _ ht.ne'
  unfold conditional
  rw [Sparse.posterior ht ht' h h' (fun U x => if x ∈ A then G U else 0),
    Sparse.thin_prod ht ht' h h',he]
  congr 1
  · have hh : univ.filter (· ∈ A) = A := by ext; simp
    unfold test
    conv_rhs => rw [← hh,sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : x ∈ A <;> simp [h]
  · simp [ind,mul_ite,← sum_filter,size]

theorem fixed_rates (h : CoreRates p t (remain t (p/t)) N δ τ σ W u)
    (hn : Fintype.card V ≤ N) (hpt : p < t) (A : Finset (Finset V))
    (ha : 0 < size p A) (he : τ ≤ (ε-σ)*size p A) :
    Close p t ε A u := by
  obtain ⟨P,hP⟩ := piece_mix h hn (A.card+1) A (Nat.lt_succ_self _)
  refine ⟨P,?_⟩
  intro G hG
  rw [channel h.ht h.ht1 h.hp hpt,div_sub' ha.ne',abs_div,abs_of_pos ha,
    div_le_iff₀ ha]
  exact (hP G hG).trans (by linarith)

end Frag.Mixture
