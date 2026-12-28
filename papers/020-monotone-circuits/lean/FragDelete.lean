import FragFlow

/-! Simultaneous deletion of exceptional neighborhoods for all records. -/
noncomputable section
namespace Frag
open Comparison Finset
open scoped Classical
variable {V B : Type} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
  [Nonempty B] {q r : ℝ} {N : ℕ}

omit [DecidableEq B] in
lemma ref_nonneg (hr : 0 ≤ r) (hr1 : r ≤ 1) (z : Mark V B) : 0 ≤ refWt r z :=
  mul_nonneg (ber_nn hr hr1 _) (by positivity)

omit [DecidableEq B] in
lemma ref_sum (r : ℝ) (V B : Type) [Fintype V] [Fintype B] [Nonempty B] [DecidableEq V] :
    (∑ z : Mark V B, refWt r z) = 1 := by
  rw [Fintype.sum_prod_type]
  simp [refWt,← mul_sum, ← sum_mul,ber_sum,Fintype.card_ne_zero]

def possible (N : ℕ) (r : ℝ) (P : Law (V → B)) (T : Finset V) (C : Finset (V × B)) :=
  ∃ Q : Law (V → B), (∀ y, 0 < Q.wt y → C ⊆ pointers y) ∧
    (∀ y, Q.wt y ≤ (N:ℝ)^(6*(C.card+1)) * P.wt y) ∧ Mask r Q (T ∪ C.image Prod.fst)

def near (T : Finset V) (C : Finset (V × B)) (A : Mark V B → Prop) (y : V → B) :=
  ∃ z, A z ∧ C ⊆ pointers y ∧ agrees (T ∪ C.image Prod.fst) z y

theorem delete_one (hr : 0 ≤ r) (hr1 : r ≤ 1) (hN : 2 ≤ N)
    (P : Law (V → B)) (T : Finset V) (C : Finset (V × B)) :
    ∃ A, mass P.wt (near T C A) ≤ cut N (6*(C.card+1)) ∧
      (¬ possible N r P T C → 1/2 < mass (refWt r) A) := by
  let c := (N:ℝ)^(6*(C.card+1))
  have hN0 : 0 < N := by omega
  have hc : 0 < c := by unfold c; positivity
  let R (z : Mark V B) (y : V → B) := C ⊆ pointers y ∧ agrees (T ∪ C.image Prod.fst) z y
  rcases transport (l := fun z => 2 * refWt r z) (r := fun y => c * P.wt y)
    (fun z => mul_nonneg (by norm_num) (ref_nonneg hr hr1 z))
    (fun y => mul_nonneg hc.le (P.nn y))
    (by rw [← mul_sum,ref_sum,mul_one]) R with ⟨M,hn,hs,hl,hc',hm⟩|⟨A,ha,hd⟩
  · have hh : possible N r P T C := by
      refine ⟨⟨fun y => ∑ z, M z y,fun y => sum_nonneg fun z _ => hn z y,hm⟩, ?_, hc',
        M,hn, fun _ => rfl,hl,fun z y h => (hs _ _ h).2⟩
      intro y hy
      obtain ⟨z,hz⟩ := pos_sum hy
      exact (hs z y hz).1
    exact ⟨fun _ => False, by simpa [near,mass] using (cut_pos hN (6*(C.card+1))).le,
      fun h => (h hh).elim⟩
  · refine ⟨A,?_,fun _ => ?_⟩
    · change mass P.wt (near T C A) ≤ c⁻¹
      rw [← one_div,le_div_iff₀ hc,mul_comm]
      refine le_trans (le_of_eq ?_) hd.le
      unfold mass
      rw [mul_sum]
      exact sum_congr rfl fun y _ => by simp [near,R,mul_ite]
    · have h : (1:ℝ) < 2 * mass (refWt r) A := by simpa [mass,mul_sum,mul_ite] using ha
      linarith

lemma binomial_small {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    (1+x)^m * (1-m*x) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,Nat.cast_succ,mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) ih
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg x)]

lemma delete_sum (X : Type) [Fintype X] [DecidableEq X] (hN : 2 ≤ N)
    (hn : Fintype.card X ≤ N^2) :
    (∑ C : Finset X, cut N (6*(C.card+1))) ≤ 2 * cut N 6 := by
  have hc := (cut_pos hN 6)
  have he (C : Finset X) : cut N (6*(C.card+1)) = (cut N 6)^C.card * cut N 6 := by
    rw [cut,cut,pow_mul,pow_succ,mul_inv,inv_pow ((N:ℝ)^6),mul_comm]
  simp_rw [he]
  rw [← sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ hc.le
  have hh : (∑ C : Finset X, (cut N 6)^C.card) = (1+cut N 6)^(Fintype.card X) := by
    simpa [add_comm] using binom (univ : Finset X) (cut N 6) 1
  rw [hh]
  have h1 : (Fintype.card X:ℝ) * cut N 6 ≤ 1/2 := by
    have hn' : (2:ℝ) ≤ N := by exact_mod_cast hN
    have hpos : (0:ℝ) < N := by linarith
    rw [cut,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    have hh : (Fintype.card X:ℝ) ≤ (N:ℝ)^2 := by exact_mod_cast hn
    rw [show (N:ℝ)^6 = (N:ℝ)^2*(N:ℝ)^4 by ring]
    exact mul_le_mul hh (hn'.trans (le_self_pow₀ (by linarith) (by decide)))
      (by norm_num) (by positivity)
  have hh' := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (1+cut N 6)^Fintype.card X)
  linarith [binomial_small hc.le (Fintype.card X)]

theorem delete_all (hr : 0 ≤ r) (hr1 : r ≤ 1) (hN : 2 ≤ N)
    (hn : Fintype.card (V × B) ≤ N^2) (P : Law (V → B)) (T : Finset V) :
    ∃ (A : Finset (V × B) → Mark V B → Prop) (S : (V → B) → Prop),
      1 - 2*cut N 6 ≤ mass P.wt S ∧
      (∀ y, S y → ∀ C, ¬ near T C (A C) y) ∧
      ∀ C, ¬ possible N r P T C → 1/2 < mass (refWt r) (A C) := by
  choose A ha hb using delete_one hr hr1 hN P T
  let D (y : V → B) := ∃ C, near T C (A C) y
  refine ⟨A,fun y => ¬D y,?_,fun y hy C h => hy ⟨C,h⟩,hb⟩
  rw [mass_neg,P.total]
  refine sub_le_sub_left ?_ _
  refine (mass_cover P.nn univ (fun C => near T C (A C)) ?_).trans
    ((sum_le_sum (fun C _ => ha C)).trans (delete_sum _ hN hn))
  rintro y _ ⟨C,hC⟩
  exact ⟨C,mem_univ _,hC⟩

end Frag
