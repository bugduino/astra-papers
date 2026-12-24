import BoxTest
import LocalCounts
noncomputable section
namespace Candidate.Box
open Finset Filter
open scoped Classical ComplexConjugate

variable {A : Type} [Fintype A] [AddCommGroup A]

/-- Open geometric input for a given pair of encoded unit arrays.
At some finite dimensions it must be impossible to achieve exponential
relative precision on every wiring at exponential savings in the product
of the local selector costs. The arrays themselves are fixed before k. -/
def Obstruction (u v : A → ℂ) (d : ℝ) : Prop :=
  ∀ (k : ℕ) (ρ : ℝ), 0 < k → 0 ≤ ρ → ρ < 1 →
    ∃ n m : ℕ, 0 < n ∧ 0 < m ∧
    ∀ T : Finset (Fin n × Fin m → Bool),
     (∀ a ∈ T, ∀ b, number a = number b → b ∈ T) →
     (∀ s ∈ T, (∏ j, (localSet s j).card * (d^k)^(number (fun i => s (j,i)))) ≤ ρ^(n*m)) →
     ¬ fits u v k T (ρ^(n*m))

theorem Obstruction.gap {u v : A → ℂ} (hu : mass u = 1) (hv : mass v = 1)
    {d : ℝ} (hd : 0 ≤ d) (H : Obstruction u v d) : ‖cross u v‖^2 ≤ d := by
  by_contra! h
  obtain ⟨k,ρ,hk,hr,hr',G⟩ := truncate_box u v hu hv hd h
  obtain ⟨n,m,_,_,W⟩ := H k ρ hk hr hr'
  obtain ⟨T,ht,t1,_,t2⟩ := G (Fin n × Fin m)
  simp only [Fintype.card_prod,Fintype.card_fin] at ht t2
  exact W T t1 (fun s hs => site_count s (t2 s hs)) ht

end Candidate.Box
