import Agreement.Width

namespace Agreement
noncomputable section
open Finset Module
open scoped Classical Matrix

variable {F Y : Type} [Field F] [Fintype F] [AddCommGroup Y] [Module F Y]
  {n w : ℕ} {a s ρ h k g : ℝ}

def flipLaw (p : Law (Mat F n)) : Law (Mat F n) where
  wt A := p.wt Aᵀ
  pos _ := p.pos _
  total := ((Matrix.transposeLinearEquiv _ _ F F).toEquiv.sum_comp p.wt).trans p.total

def Predictor.flip (P : Predictor F Y n w) : Predictor F Y n w where
  left A := P.right Aᵀ
  right X := P.left Xᵀ
  f i A := P.g i Aᵀ
  g i X := P.f i Xᵀ
  C := P.C

def flipProj (π : Mat F n →ₗ[F] Y) : Mat F n →ₗ[F] Y :=
  π.comp (Matrix.transposeLinearEquiv _ _ F F).toLinearMap

theorem flip_success (P : Predictor F Y n w) (π : Mat F n →ₗ[F] Y)
    (p q : Law (Mat F n)) :
    (flipLaw q).success (flipLaw p) (P.flip.hit (flipProj π)) = p.success q (P.hit π) := by
  let e := (Matrix.transposeLinearEquiv (Fin n) (Fin n) F F).toEquiv
  have he (A X : Mat F n) : P.flip.hit (flipProj π) A X ↔ P.hit π Xᵀ Aᵀ := by
    change P.flip.eval A X = π (A*X)ᵀ ↔ P.eval Xᵀ Aᵀ = π (Xᵀ * Aᵀ)
    rw [Matrix.transpose_mul]
    simp only [Predictor.eval,Predictor.flip,add_comm (P.right Aᵀ),mul_comm (P.g _ _)]
  have he' (A : Mat F n) :
      (flipLaw p).prob (univ.filter (P.flip.hit (flipProj π) A)) =
      p.prob (univ.filter fun X => P.hit π X Aᵀ) := by
    simp only [Law.prob,sum_filter,he,flipLaw]
    exact e.sum_comp (fun X => if P.hit π X Aᵀ then p.wt X else 0)
  rw [Law.success,Law.success,p.swap q _ univ]
  simp_rw [he']
  exact e.sum_comp fun A => q.wt A * p.prob (univ.filter fun X => P.hit π X A)

/-- The fractions allowed in Theorem 2.1. No preferred choice of the smaller space. -/
def Fractions (s h g k : ℝ) : Prop :=
  s ≤ h ∧ s ≤ g ∧ s ≤ k ∧
  ((1-s^2/128 ≤ h ∧ 1-s^2/128 ≤ g) ∨ (1-s^2/128 ≤ h ∧ 1-s^2/128 ≤ k) ∨
    (1-s^2/128 ≤ g ∧ 1-s^2/128 ≤ k))

theorem Fractions.orient (e : Fractions s h g k) :
    (1-s^2/128 ≤ h ∧ 1+s-s^2/128 ≤ g+k) ∨ (1-s^2/128 ≤ g ∧ 1+s-s^2/128 ≤ h+k) := by
  rcases e with ⟨_,_,_,⟨a,b⟩|⟨a,b⟩|⟨a,b⟩⟩
  · exact Or.inl ⟨a,by linarith⟩
  · exact Or.inl ⟨a,by linarith⟩
  · exact Or.inr ⟨a,by linarith⟩

def maxAtom (p : Law (Mat F n)) := univ.sup' univ_nonempty p.wt

def entropy (p : Law (Mat F n)) := -Real.logb (Q F) (maxAtom p) / (n:ℝ)^2

theorem entropy_cap (p : Law (Mat F n)) (hn : 0 < (n:ℝ)) (X : Mat F n) :
    p.wt X ≤ Q F ^ (-(entropy p*n*n)) := by
  have hq := field_gt F
  have hn' : 0 < maxAtom p := by
    by_contra! h
    have hh : ∑ i, p.wt i ≤ 0 := sum_nonpos fun i hi => (le_sup' p.wt hi).trans h
    rw [p.total] at hh
    norm_num at hh
  have he : -(entropy p*n*n) = Real.logb (Q F) (maxAtom p) := by
    unfold entropy
    field_simp
    ring
  rw [he, Real.rpow_logb (by linarith : 0 < Q F) hq.ne' hn']
  exact le_sup' p.wt (mem_univ X)

variable [FiniteDimensional F Y]

theorem width (P : Predictor F Y n w) (π : Mat F n →ₗ[F] Y)
    (sur : Function.Surjective π) (p q : Law (Mat F n))
    (frac : Fractions s (entropy p) (entropy q) (finrank F Y / (n:ℝ)^2))
    (sg : 0 < s) (s1 : s ≤ 1) (hn : 96/s ≤ (n:ℝ))
    (hp : 0 < ρ) (win : ρ ≤ p.success q (P.hit π))
    (budget : cost F ρ ≤ s^2*(n:ℝ)^2/1024) : s*(n:ℝ)^2/4 ≤ (w:ℝ) := by
  have n0 : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) hn
  have sn : 96 ≤ s*n := by rw [mul_comm]; exact (div_le_iff₀ sg).mp hn
  have d : (finrank F Y : ℝ)/(n:ℝ)^2*n*n ≤ finrank F Y := by
    rw [mul_assoc, ← sq,div_mul_cancel₀ _ (by positivity)]
  rw [sq (n:ℝ), ← mul_assoc] at budget ⊢
  rcases frac.orient with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact oriented_width P π sur p q (entropy_cap p n0) (entropy_cap q n0) d ha hb sg s1 sn hp win budget
  · have hs : Function.Surjective (flipProj π) :=
      sur.comp (Matrix.transposeLinearEquiv (Fin n) (Fin n) F F).surjective
    exact oriented_width P.flip _ hs (flipLaw q) (flipLaw p)
      (fun A => entropy_cap q n0 Aᵀ) (fun X => entropy_cap p n0 Xᵀ) d ha hb sg s1 sn hp
      (by rw [flip_success]; exact win) budget

end
end Agreement
