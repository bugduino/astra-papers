import Agreement.Receivers
import Agreement.Channels

namespace Agreement
noncomputable section
open Finset Module
open scoped Classical
variable {F Y : Type} [Field F] [Fintype F] [AddCommGroup Y] [Module F Y] {n w t : ℕ} {s ρ : ℝ}

def errorSum (C : Fin t → Mat F n) (v : Fin t → Mat F n → Mat F n → F) (A X : Mat F n) :=
  ∑ i, v i A X • C i

/-- Scalar corrections can depend arbitrarily on the pair, including on earlier gates. -/
theorem extra_gates (P : Predictor F (Mat F n) n w)
    (C : Fin t → Mat F n) (v : Fin t → Mat F n → Mat F n → F)
    (small : (t:ℝ) ≤ (1-s)*n^2)
    (sg : 0 < s) (s1 : s ≤ 1) (hn : 96/s ≤ (n:ℝ)) (hp : 0 < ρ)
    (win : ρ ≤ (randomMat F n).success (randomMat F n)
      (fun A X => P.eval A X + errorSum C v A X = A*X))
    (budget : cost F ρ ≤ s^2*(n:ℝ)^2/1024) : Guarantees F n s (cost F ρ) w := by
  let U := Submodule.span F (Set.range C)
  have he (A X) : errorSum C v A X ∈ U :=
    Submodule.sum_mem _ (fun i _ => U.smul_mem _ (Submodule.subset_span (Set.mem_range_self i)))
  have e : finrank F U ≤ t := by simpa only [Fintype.card_fin] using (finrank_range_le_card (R:=F) C)
  exact corrections P U _ he ((Nat.cast_le.mpr e).trans small) sg s1 hn hp win budget

theorem corrected_menu {J : ℕ} (hj : 0 < J)
    (widths : Fin J → ℕ) (hw : ∀ i, widths i ≤ w)
    (P : ∀ i, Predictor F (Mat F n) n (widths i))
    (U : Fin J → Submodule F (Mat F n)) (E : Fin J → Mat F n → Mat F n → Mat F n)
    (err : ∀ i A X, E i A X ∈ U i) (small : ∀ i, (finrank F (U i):ℝ) ≤ (1-s)*n^2)
    (sg : 0 < s) (s1 : s ≤ 1) (hn : 96/s ≤ (n:ℝ)) (hp : 0 < ρ)
    (win : ρ ≤ (randomMat F n).success (randomMat F n)
      (fun A X => ∃ i, (P i).eval A X + E i A X = A*X))
    (budget : max 1 (Real.logb (Q F) (4*J/ρ)) ≤ s^2*(n:ℝ)^2/1024) :
    Guarantees F n s (max 1 (Real.logb (Q F) (4*J/ρ))) w := by
  letI : Nonempty (Fin J) := ⟨⟨0,hj⟩⟩
  let p := randomMat F n
  obtain ⟨i,hi⟩ := p.pick_rule p (fun i A X => (P i).eval A X + E i A X = A*X) win
  rw [Fintype.card_fin] at hi
  rw [← menu_cost] at budget ⊢
  exact Guarantees.raise
    (corrections (P i) (U i) _ (err i) (small i) sg s1 hn (by positivity) hi budget)
    sg (le_trans zero_le_one (le_max_left _ _)) (Nat.cast_le.mpr (hw i))

omit [Fintype F] in
theorem Guarantees.lower {a v : ℝ} (h : Guarantees F n s a v)
    (hs : 0 < s) (ha : 0 < a) :
    max (s*(n:ℝ)^2/4) (s^3*ordinaryRank F n/(24000*a)) ≤ v := by
  apply max_le h.1
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [(le_div_iff₀ (by positivity : 0 < s^3)).mp h.2]

/-- Corollary 5.4. The list is indexed by the chosen responders.
Coins can be fixed separately for each such list. -/
theorem workers {b : ℕ} {I : Type} [Fintype I] (coins : Law I)
    (A B : I → Fin w → Mat F n → Mat F b)
    (L : I → (Fin w → Mat F b) →ₗ[F] Mat F n)
    (C : I → Fin t → Mat F n) (v : I → Fin t → Mat F n → Mat F n → F)
    (small : (t:ℝ) ≤ (1-s)*n^2) (sg : 0 < s) (s1 : s ≤ 1) (hn : 96/s ≤ (n:ℝ))
    (hp : 0 < ρ) (win : ρ ≤ ∑ j, coins.wt j *
      (randomMat F n).success (randomMat F n)
        (fun X Z => L j (fun i => A j i X * B j i Z) + errorSum (C j) (v j) X Z = X*Z))
    (budget : cost F ρ ≤ s^2*(n:ℝ)^2/1024) :
    max (s*(n:ℝ)^2/4) (s^3*ordinaryRank F n/(24000*cost F ρ)) ≤ (w:ℝ)*ordinaryRank F b := by
  obtain ⟨j,hj⟩ := coins.witness _ win
  obtain ⟨k,P,hk,eq⟩ := compile_list _ (exact_scheme F b) 0 0 (A j) (B j) (L j)
  have hw : ρ ≤ (randomMat F n).success (randomMat F n)
      (fun X Z => P.eval X Z + errorSum (C j) (v j) X Z = X*Z) := by
    simpa only [eq,Pi.zero_apply,zero_add] using hj
  have hc : 0 < cost F ρ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  exact ((extra_gates P (C j) (v j) small sg s1 hn hp hw budget).lower sg hc).trans hk

/-- Specialization of Corollary 5.4 to an unassisted linear decoder. -/
theorem linear_workers {b : ℕ} {I : Type} [Fintype I] (coins : Law I)
    (A B : I → Fin w → Mat F n → Mat F b)
    (L : I → (Fin w → Mat F b) →ₗ[F] Mat F n)
    (hn : 96 ≤ n) (hp : 0 < ρ)
    (win : ρ ≤ ∑ j, coins.wt j * (randomMat F n).success (randomMat F n)
      (fun X Z => L j (fun i => A j i X * B j i Z) = X*Z))
    (budget : cost F ρ ≤ (n:ℝ)^2/1024) :
    max ((n:ℝ)^2/4) (ordinaryRank F n/(24000*cost F ρ)) ≤ (w:ℝ)*ordinaryRank F b := by
  have hn' : 96 ≤ (n:ℝ) := by exact_mod_cast hn
  have e := workers (s:=1) (ρ:=ρ) coins A B L (t:=0) 0 0
    (by simp) zero_lt_one le_rfl (by simpa using hn') hp
    (by simpa [errorSum] using win) (by simpa using budget)
  simpa using e

/-- Section 5.4, reduction at the actual bilinear cost of the scalar product. -/
theorem extension_reduction {K : Type} [Field K] [Algebra F K] {r : ℝ}
    (expansion : Scheme (⊤ : Submodule F K) ⊤ (fun x y => x*y) r)
    (A B : Fin w → Mat F n → K) (L : (Fin w → K) →ₗ[F] Y) (a b : Mat F n → Y)
    (π : Mat F n →ₗ[F] Y) (sur : Function.Surjective π) (p q : Law (Mat F n))
    (frac : Fractions s (entropy p) (entropy q) (finrank F Y / (n:ℝ)^2))
    (sg : 0 < s) (s1 : s ≤ 1) (hn : 96/s ≤ (n:ℝ)) (hp : 0 < ρ)
    (win : ρ ≤ p.success q (fun X Z => a X + b Z + L (fun i => A i X * B i Z) = π (X*Z)))
    (budget : cost F ρ ≤ s^2*(n:ℝ)^2/1024) :
    Guarantees F n s (cost F ρ) (w*r) := by
  obtain ⟨k,P,hk,eq⟩ := compile_list _ expansion a b A B L
  have hw : ρ ≤ p.success q (P.hit π) := by
    refine win.trans (p.enlarge q ?_)
    intro X Z hh
    unfold Predictor.hit
    rw [eq]
    exact hh
  exact Guarantees.raise (one_smaller P π sur p q frac sg s1 hn hp hw budget)
    sg (le_trans zero_le_one (le_max_left _ _)) hk

theorem small_extensions (F K : Type) [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
    (he : finrank F K ≤ 18) :
    Scheme (⊤ : Submodule F K) ⊤ (fun x y => x*y) (18*(finrank F K:ℝ)) :=
  (scalar_expansion F K).mono (by
    have e : (finrank F K:ℝ) ≤ 18 := by exact_mod_cast he
    nlinarith [Nat.cast_nonneg (α:=ℝ) (finrank F K)])

end
end Agreement
