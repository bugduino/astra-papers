import Agreement.Applications
import Agreement.FieldInterpolation

/-! Explicit interface to Theorems 4.1, 4.2(c), and 4.3 of Pieltant–Randriam,
arXiv:1305.5166. No external result is introduced as a Lean axiom. -/
namespace Agreement
noncomputable section
open Module
open scoped Classical
variable {F K Y : Type} [Field F] [Fintype F] [Field K] [Algebra F K]
  [FiniteDimensional F K] [AddCommGroup Y] [Module F Y] {n w : ℕ} {s ρ : ℝ}

def publishedCost (q p e : ℝ) :=
  if q = 2 then 189/22*e+18
  else if q = 3 then 6*e
  else if q = 4 then 87/19*e
  else if q = 5 then 9/2*e
  else 3*(1+p/(q-2+(p-1)*q/(q+1)))*e

theorem published_arithmetic {q p e : ℕ} (hq : 2 ≤ q) (hp : 2 ≤ p) (pq : p ≤ q) (he : 2 ≤ e) :
    publishedCost q p e ≤ 18*(e:ℝ) := by
  have ee : 2 ≤ (e:ℝ) := by exact_mod_cast he
  unfold publishedCost
  split_ifs with h₂ h₃ h₄ h₅
  · linarith
  · linarith
  · linarith
  · linarith
  have q6 : 6 ≤ q := by
    norm_cast at h₂ h₃ h₄ h₅
    omega
  have q' : 6 ≤ (q:ℝ) := by exact_mod_cast q6
  have p' : 2 ≤ (p:ℝ) := by exact_mod_cast hp
  have pq' : (p:ℝ) ≤ q := by exact_mod_cast pq
  have h : 0 ≤ ((p:ℝ)-1)*q/(q+1) := by
    have e' : 0 ≤ (p:ℝ)-1 := by linarith
    positivity
  have cut : (p:ℝ)/(q-2+(p-1)*q/(q+1)) ≤ 2 :=
    (div_le_iff₀ (by linarith)).mpr (by linarith)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith

/-- External mathematical input, isolated from the proofs over the base field.
Only degrees above 18 with fewer than 2e−1 base-field elements use this input. -/
def CitedMultiplication (F K : Type) [Field F] [Fintype F] [Field K] [Algebra F K]
    [FiniteDimensional F K] : Prop :=
  18 < finrank F K → Fintype.card F < 2*finrank F K-1 →
  ∃ p : ℕ, 2 ≤ p ∧ p ≤ Fintype.card F ∧
    Scheme (⊤ : Submodule F K) ⊤ (fun x y => x*y)
      (publishedCost (Fintype.card F) p (finrank F K))

theorem cost18 (ext : CitedMultiplication F K) :
    Scheme (⊤ : Submodule F K) ⊤ (fun x y => x*y) (18*(finrank F K:ℝ)) := by
  by_cases h : finrank F K ≤ 18
  · exact small_extensions F K h
  by_cases q : 2*finrank F K-1 ≤ Fintype.card F
  · apply (large_base F K q).mono
    exact_mod_cast (show 2*finrank F K-1 ≤ 18*finrank F K by omega)
  obtain ⟨p,hp,pq,c⟩ := ext (lt_of_not_ge h) (lt_of_not_ge q)
  exact c.mono (published_arithmetic Fintype.one_lt_card hp pq (by omega))

theorem extension_projected (ext : CitedMultiplication F K)
    (A B : Fin w → Mat F n → K) (L : (Fin w → K) →ₗ[F] Y) (a b : Mat F n → Y)
    (π : Mat F n →ₗ[F] Y) (sur : Function.Surjective π) (p q : Law (Mat F n))
    (frac : Fractions s (entropy p) (entropy q) (finrank F Y / (n:ℝ)^2))
    (sg : 0 < s) (s1 : s ≤ 1) (hn : 96/s ≤ (n:ℝ)) (hp : 0 < ρ)
    (win : ρ ≤ p.success q (fun X Z => a X + b Z + L (fun i => A i X * B i Z) = π (X*Z)))
    (budget : cost F ρ ≤ s^2*(n:ℝ)^2/1024) :
    Guarantees F n s (cost F ρ) (18*(finrank F K:ℝ)*w) := by
  rw [mul_comm _ (w:ℝ)]
  exact extension_reduction (cost18 ext) A B L a b π sur p q frac sg s1 hn hp win budget

theorem extension_uniform (ext : CitedMultiplication F K)
    (A B : Fin w → Mat F n → K) (L : (Fin w → K) →ₗ[F] Mat F n) (a b : Mat F n → Mat F n)
    (hn : 96 ≤ n) (hp : 0 < ρ) (win : ρ ≤ (randomMat F n).success (randomMat F n)
      (fun X Z => a X + b Z + L (fun i => A i X * B i Z) = X*Z))
    (budget : cost F ρ ≤ (n:ℝ)^2/1024) :
    (n:ℝ)^2/4 ≤ 18*(finrank F K:ℝ)*w ∧
    (ordinaryRank F n:ℝ) ≤ 24000*cost F ρ*(18*(finrank F K:ℝ)*w) := by
  obtain ⟨k,P,hk,eq⟩ := compile_list _ (cost18 ext) a b A B L
  have he : ρ ≤ (randomMat F n).success (randomMat F n) (fun X Z => P.eval X Z = X*Z) := by
    simpa only [eq] using win
  obtain ⟨hw,hb⟩ := uniform_inputs P hn hp he budget
  rw [mul_comm] at hk
  have ha : 0 < cost F ρ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  exact ⟨hw.trans hk,hb.trans (by gcongr)⟩
end
end Agreement
