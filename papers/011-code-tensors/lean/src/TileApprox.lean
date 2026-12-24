import TileProjection
import KeptCounts
noncomputable section
namespace Candidate.Box
open Finset Filter
open scoped Classical ComplexConjugate

variable {A ι : Type} [Fintype A] [Fintype ι]

def approx (u v : A → ℂ) (T : Finset (ι → Bool)) (x : ι → A) :=
  ∑ s ∈ T, pattern (matched u v) (v-matched u v) s x

def ideal (v : A → ℂ) (x : ι → A) := ∏ i, v (x i)

theorem error_mass (u v : A → ℂ) (hu : mass u = 1) (hv : mass v = 1)
    (T : Finset (ι → Bool)) :
    mass (ideal v - approx u v T) =
      ∑ s ∈ Tᶜ, weight (‖cross u v‖^2) (1-‖cross u v‖^2) s := by
  let z := matched u v
  have E : ideal v - approx u v T =
      fun x => ∑ s ∈ Tᶜ, pattern z (v-z) s x := by
    funext x
    have H := expand z (v-z) x
    rw [← sum_add_sum_compl T] at H
    simp only [Pi.sub_apply,add_sub_cancel] at H
    exact sub_eq_of_eq_add' H
  rw [E,pattern_sum (match_rest u v hu),matched_mass _ _ hu,rest_mass _ _ hu hv]

theorem truncate (u v : A → ℂ) (hu : mass u = 1) (hv : mass v = 1)
    {d : ℝ} (hd : 0 ≤ d) (gap : d < ‖cross u v‖^2) :
    ∃ (k : ℕ) (ρ : ℝ), 0 < k ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ (ι : Type) [Fintype ι], ∃ T : Finset (ι → Bool),
      mass (ideal (copies v k) - approx (copies u k) (copies v k) T) ≤ ρ^Fintype.card ι ∧
      (∀ a ∈ T, ∀ b, number a = number b → b ∈ T) ∧
      (∑ s ∈ T, weight (d^k) 1 s) ≤ ρ^Fintype.card ι ∧
      ∀ s ∈ T, ∀ U : Finset (ι → Bool), (∀ a ∈ U, number a = number s) →
        U.card * (d^k)^(number s) ≤ ρ^Fintype.card ι := by
  have hf : ‖cross u v‖^2 ≤ 1 := by
    have H := mass_nn (v-matched u v)
    rwa [rest_mass u v hu hv,sub_nonneg] at H
  obtain ⟨k,ρ,hk,hr,hr',E⟩ := two_errors hd hf gap
  refine ⟨k,ρ,hk,hr,hr',?_⟩
  intro ι fi
  obtain ⟨X,Y⟩ := E ι
  refine ⟨keep ι ((‖cross u v‖^2)^k) (d^k),?_,fun _ ha _ h => same_class ha h,X,?_⟩
  · rw [error_mass _ _ (by rw [copies_mass,hu,one_pow]) (by rw [copies_mass,hv,one_pow]),
      copies_cross,norm_pow,← pow_mul,Nat.mul_comm,pow_mul]
    rw [← pow_mul,Nat.mul_comm,pow_mul] at Y
    exact Y
  · intro s hs U h
    exact (count_budget (pow_nonneg hd _) hs U h).trans X
end Candidate.Box
