import BoxCert
import StationaryGap
noncomputable section
namespace Candidate.Box
open Finset Filter
open scoped Classical ComplexConjugate

variable {R A : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A] {t : ℕ}

def target (C : HalfCode R A t) (σ : (R → A) → Bool) (x : R → A) :=
  if x ∈ C.words then marked (σ x) 1 else 0

def Certified (t : ℕ) (u : (R → A) → ℂ) (d : ℝ) :=
  ∀ C : HalfCode R A t, ∀ σ, Witness u (target C σ) d

theorem target_norm (C : HalfCode R A t) (σ : (R → A) → Bool) :
    mass (target C σ) = (Fintype.card A : ℝ)^t := by
  have E (x) : ‖target C σ x‖^2 = if x ∈ C.words then (1:ℝ) else 0 := by
    unfold target marked
    split_ifs <;> simp
  have H := C.word_count
  rw [Fintype.card_coe] at H
  simp [mass,E,← sum_filter,H]

theorem target_cross (C : HalfCode R A t) (σ : (R → A) → Bool) (u : (R → A) → ℂ) :
    ‖cross u (target C σ)‖ = ‖∑ x ∈ C.words, marked (σ x) (u x)‖ := by
  have E : cross u (target C σ) = conj (∑ x ∈ C.words, marked (σ x) (u x)) := by
    rw [cross,map_sum]
    have F (x) : conj (u x) * target C σ x =
        if x ∈ C.words then conj (marked (σ x) (u x)) else 0 := by
      unfold target marked
      split_ifs <;> simp
    simp [F,← sum_filter]
  rw [E,Complex.norm_conj]

theorem Certified.cap {u : (R → A) → ℂ} {d : ℝ} (hd : 0 ≤ d)
    (H : Certified t u d) :
    SignedCap t u (d * (Fintype.card A : ℝ)^t * mass u) := by
  intro C σ
  have L := (H C σ).bound hd
  rw [target_norm,target_cross] at L
  exact L.trans (le_of_eq (by ring))

theorem Certified.copies {u : (R → A) → ℂ} {d : ℝ} (hd : 0 ≤ d) {n : ℕ}
    (H : Certified t (tensorEntries u n) (d^n)) :
    SignedCap t (tensorEntries u n) ((d * (Fintype.card A : ℝ)^t * mass u)^n) := by
  have E := H.cap (pow_nonneg hd n)
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,tensorEntries_mass,← pow_mul,
    Nat.mul_comm n t,pow_mul,← mul_pow,← mul_pow] at E
  exact E
end Candidate.Box
