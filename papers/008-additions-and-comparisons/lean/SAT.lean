import GrowthRate
import AsymCost
import Feasible
namespace Astra.Study
noncomputable section
open Classical Finset CNF Cert Scales Rate
variable {L N B c t : ℕ}

lemma alpha_identity : alpha = 4/(1 + Real.log 5 / Real.log 2) := by
  have hh : Real.log 256 = 8*Real.log 2 := by
    rw [show (256:ℝ) = 2^8 by norm_num,Real.log_pow]
    norm_num
  have hu : Real.log 100 = 2*Real.log 2 + 2*Real.log 5 := by
    rw [show (100:ℝ) = 2^2*5^2 by norm_num,Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow,Real.log_pow]
    norm_num
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h5 := Real.log_pos (by norm_num : (1:ℝ) < 5)
  rw [alpha,hh,hu]
  field_simp
  <;> ring

lemma alpha_pos : 0 < alpha :=
  div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

lemma packing_space (hb : 1 ≤ B) (hl : 0 < L)
    (h1 : CNF.width N ≤ B*L) (h2 : CNF.width (4*N) ≤ B*L)
    (hc : 64*B*L*(1+t+c) ≤ 5*N+1) : t+3*c ≤ 4*N ∧ need N c ≤ N := by
  have he : 1 ≤ B*L := Nat.mul_pos hb hl
  have hu : 6*(B*L)*(1+t+c) ≤ N := by
    rw [mul_assoc 64] at hc
    rw [mul_assoc 6]
    rw [mul_assoc 64] at hc
    omega
  constructor
  · have hh := Nat.mul_le_mul_right (1+t+c) he
    rw [mul_assoc] at hu
    omega
  · unfold need front stride
    calc
      _ ≤ B*L+B*L + c*(3*(1+B*L)) := by gcongr
      _ ≤ 6*(B*L)*(1+t+c) := by nlinarith
      _ ≤ _ := hu

def Required (N : ℕ) (gates : ℕ) :=
  (∀ (n : ℕ) (A : Set (Fn (Fin (5*N+1)))) (f : Fn (Fin (5*N+1))) (K : ℝ),
    Positive _ n A → f ∈ A → Approximates (flagged N) K f → gates ≤ n) ∧
  (∀ (n : ℕ) (A : Set (Fn (Fin (5*N+1)))) (f a : Fn (Fin (5*N+1))) (K : ℝ),
    Signed _ n A → f ∈ A → Supports (flagged N) a → (∀ x, |a x - f x| ≤ K) → gates ≤ n)

theorem encoded_sat (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ gates : ℕ, (5*(N:ℝ)+1)^(alpha-ε) ≤ gates ∧ Required N gates := by
  obtain ⟨C,hC⟩ := has_constant
  let γ := max 0 (alpha-ε)
  have hh : γ < alpha := max_lt alpha_pos (by linarith)
  obtain ⟨N₀,hN₀⟩ := Rate.choose_scale (le_max_left _ _) hh (4096*ceilingFactor C^9)
  refine ⟨N₀,fun N hN => ?_⟩
  obtain ⟨r,hp,hr,hg,B,hB,h1,h2,hfit⟩ := hN₀ N hN
  let L := 100*r
  let T := 2^L
  have hr' : 4096 ≤ r := by omega
  have hl : 0 < L := by unfold L; omega
  have hL : 2^51 ≤ L := by unfold L; omega
  have ht : 0 < T := by unfold T; positivity
  let s := param L T hl ht
  have hs := feasible hl ht hL (show T = 2^L from rfl)
  have ready := sat_parameters hl ht hr' (show L = 100*r from rfl) (show T = 2^L from rfl) hC
  have hc := clauses_est hl ht (by omega) (show L = 100*r from rfl) (show T = 2^L from rfl) C
  have hu := packing_space hB hl h1 h2 ((Nat.mul_le_mul_left _ hc).trans hfit)
  obtain ⟨p,⟨hf⟩⟩ := sat_bound hs ready hp hu.1 hu.2
  refine ⟨ell L T * u L T,?_,?_,?_⟩
  · have he : 256^L ≤ ell L T * u L T := by
      have ht' : 256^L = T^8 := by
        unfold T
        rw [pow_right_comm,show (2:ℕ)^8 = 256 by decide]
      have hlarge : 0 < 2^203*L^13 := by positivity
      rw [ht']
      exact (Nat.le_mul_of_pos_left _ hlarge).trans (le_of_eq (by unfold ell u; ring))
    exact (Real.rpow_le_rpow_of_exponent_le (by have := Nat.cast_nonneg (α:=ℝ) N; linarith :
      1 ≤ 5*(N:ℝ)+1) (le_max_right 0 (alpha-ε))).trans (hg.trans (by exact_mod_cast he))
  · intro n A f K net out ha
    exact positive_lower hf (binary_flagged N) net out ha
  · intro n A f a K net out hs err
    exact signed_bounded_error hf net out hs err

#print axioms encoded_sat
#print axioms alpha_identity
end
end Astra.Study
