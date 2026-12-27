import Agreement.Theorems
namespace Agreement
noncomputable section
open Finset Module
open scoped Classical
variable {F Y Z : Type} [Field F] [Fintype F] [AddCommGroup Y] [Module F Y]
  [AddCommGroup Z] [Module F Z] {n w : ℕ} {s ρ : ℝ}

section Laws
variable {I J R : Type} [Fintype I] [Fintype J] [Fintype R]
theorem Law.enlarge (p : Law I) (q : Law J) {A B : I → J → Prop}
    (h : ∀ i j, A i j → B i j) : p.success q A ≤ p.success q B := by
  apply sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (q.mono (fun j hj => mem_filter.mpr ⟨mem_univ _, h i j (mem_filter.mp hj).2⟩)) (p.pos i)

theorem Law.pick_rule [Nonempty R] (p : Law I) (q : Law J) (H : R → I → J → Prop)
    (win : ρ ≤ p.success q (fun i j => ∃ r, H r i j)) :
    ∃ r, ρ / Fintype.card R ≤ p.success q (H r) := by
  have he : ρ ≤ ∑ r, p.success q (H r) := by
    refine win.trans ?_
    unfold success
    rw [sum_comm]
    apply sum_le_sum
    intro i _
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (p.pos i)
    simp only [prob,sum_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro j _
    have hn (r : R) (_ : r ∈ univ) : (0:ℝ) ≤ if H r i j then q.wt j else 0 := by
      split_ifs
      exact q.pos _
      exact le_rfl
    split_ifs with h
    · obtain ⟨r,hr⟩ := h
      simpa only [if_pos hr] using single_le_sum hn (mem_univ r)
    · exact sum_nonneg hn
  obtain ⟨r,_,hr⟩ := exists_max_image univ (fun r => p.success q (H r)) univ_nonempty
  refine ⟨r,(div_le_iff₀' (by positivity)).mpr ?_⟩
  have e := sum_le_sum (s:=univ) (fun i hi => hr i hi)
  rw [sum_const,card_univ,nsmul_eq_mul] at e
  exact he.trans e

theorem Law.fix_coins (coins : Law R) (p : Law I) (q : Law J) (H : R → I → J → Prop)
    (win : ρ ≤ ∑ r, coins.wt r * p.success q (H r)) : ∃ r, ρ ≤ p.success q (H r) :=
  coins.witness _ win
end Laws

def Predictor.readout (P : Predictor F Y n w) (L : Y →ₗ[F] Z) : Predictor F Z n w where
  left A := L (P.left A)
  right X := L (P.right X)
  f := P.f
  g := P.g
  C i := L (P.C i)

omit [Fintype F] in
theorem Predictor.readout_eval (P : Predictor F Y n w) (L : Y →ₗ[F] Z) (A X : Mat F n) :
    (P.readout L).eval A X = L (P.eval A X) := by
  simp [Predictor.readout,Predictor.eval,map_sum]

abbrev randomMat (F : Type) [Field F] [Fintype F] (n : ℕ) := uniformLaw (Mat F n)

def Guarantees (F : Type) [Field F] (n : ℕ) (s a w : ℝ) :=
  s*(n:ℝ)^2/4 ≤ w ∧ (ordinaryRank F n : ℝ) ≤ 24000*a*w/s^3

omit [Fintype F] in
theorem Guarantees.raise {a u v : ℝ} (h : Guarantees F n s a u)
    (hs : 0 < s) (ha : 0 ≤ a) (hu : u ≤ v) : Guarantees F n s a v := by
  exact ⟨h.1.trans hu,h.2.trans (by gcongr)⟩

/-- Corollary 5.1. All correction functions into a fixed subspace are allowed. -/
theorem corrections (P : Predictor F (Mat F n) n w) (U : Submodule F (Mat F n))
    (E : Mat F n → Mat F n → Mat F n) (err : ∀ A X, E A X ∈ U)
    (small : (finrank F U:ℝ) ≤ (1-s)*n^2)
    (sg : 0 < s) (s1 : s ≤ 1) (hn : 96/s ≤ (n:ℝ)) (hp : 0 < ρ)
    (win : ρ ≤ (randomMat F n).success (randomMat F n) (fun A X => P.eval A X + E A X = A*X))
    (budget : cost F ρ ≤ s^2*(n:ℝ)^2/1024) :
    Guarantees F n s (cost F ρ) w := by
  have hn0 : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) hn
  have frac : Fractions s (entropy (randomMat F n)) (entropy (randomMat F n))
      (finrank F (Mat F n ⧸ U) / (n:ℝ)^2) := by
    rw [uniform_entropy F hn0]
    refine ⟨s1,s1,?_,Or.inl ⟨by nlinarith,by nlinarith⟩⟩
    apply (le_div_iff₀ (by positivity)).mpr
    have e : (finrank F (Mat F n ⧸ U):ℝ) + finrank F U = (n:ℝ)*n := by
      exact_mod_cast U.finrank_quotient_add_finrank.trans (dimMat F n)
    linarith only [e,small]
  refine one_smaller (P.readout U.mkQ) U.mkQ U.mkQ_surjective _ _ frac sg s1 hn hp
    (win.trans (Law.enlarge _ _ ?_)) budget
  intro A X he
  change P.eval A X + E A X = A*X at he
  unfold Predictor.hit
  rw [Predictor.readout_eval,← he,map_add,show U.mkQ (E A X) = 0 from
    (Submodule.Quotient.mk_eq_zero U).mpr (err A X),add_zero]

theorem menu_cost (F : Type) [Field F] [Fintype F] (ρ : ℝ) (J : ℕ) :
    cost F (ρ/J) = max 1 (Real.logb (Q F) (4*J/ρ)) := by
  rw [cost,div_div_eq_mul_div]

/-- Corollary 5.2. A successful input can be served by any member of the menu. -/
theorem menu {J : ℕ} (hj : 0 < J) (π : Mat F n →ₗ[F] Y) (sur : Function.Surjective π)
    (p q : Law (Mat F n)) (widths : Fin J → ℕ) (hw : ∀ i, widths i ≤ w)
    (P : ∀ i, Predictor F Y n (widths i))
    (frac : Fractions s (entropy p) (entropy q) (finrank F Y / (n:ℝ)^2))
    (sg : 0 < s) (s1 : s ≤ 1) (hn : 96/s ≤ (n:ℝ)) (hp : 0 < ρ)
    (win : ρ ≤ p.success q (fun A X => ∃ i, (P i).hit π A X))
    (budget : max 1 (Real.logb (Q F) (4*J/ρ)) ≤ s^2*(n:ℝ)^2/1024) :
    Guarantees F n s (max 1 (Real.logb (Q F) (4*J/ρ))) w := by
  letI : Nonempty (Fin J) := ⟨⟨0,hj⟩⟩
  obtain ⟨i,hi⟩ := p.pick_rule q (fun i => (P i).hit π) win
  rw [Fintype.card_fin] at hi
  rw [← menu_cost] at budget ⊢
  exact Guarantees.raise (one_smaller (P i) π sur p q frac sg s1 hn (by positivity) hi budget)
    sg (le_trans zero_le_one (le_max_left _ _)) (Nat.cast_le.mpr (hw i))
end
end Agreement
