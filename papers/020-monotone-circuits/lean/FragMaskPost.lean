import FragLocal

/-! The local projection bound gives the simultaneous posterior-mask
test via weak matching and shattering. -/
noncomputable section
namespace Frag
open Comparison Finset
open scoped Classical
variable {V B : Type} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
  [Nonempty B] {G q d a ε r p : ℝ} {S : (V → B) → Prop} {T : Finset V}
  {P : Law (V → B)} {u k N : ℕ}

lemma fail_increasing (hq : 0 ≤ q) (hqp : q ≤ p) (hp : p ≤ 1) (D : Finset V → Prop)
    (hd : ∀ U W, U ⊆ W → D W → D U) : fail q D ≤ fail p D := by
  let E (U : Finset V) := ¬D U
  rw [fail_mass,fail_mass,mass_ind,mass_ind]
  rcases hq.eq_or_lt with he|hpos
  · subst q
    have hz (U : Finset V) (hu : U ≠ ∅) : ber 0 U = 0 := by
      simp [ber,zero_pow (card_pos.mpr (nonempty_iff_ne_empty.mpr hu)).ne']
    rw [sum_eq_single_of_mem ∅ (mem_univ _) (fun U _ hu => by rw [hz U hu,zero_mul]),
      show ber 0 (∅ : Finset V) = 1 by simp [ber],one_mul]
    conv_lhs => rw [← one_mul (ind _ _), ← ber_sum p V,sum_mul]
    refine sum_le_sum fun U _ => mul_le_mul_of_nonneg_left ?_ (ber_nn hqp hp _)
    by_cases h : D U
    · simp [ind,h,hd _ _ (empty_subset _) h]
    · simp [ind,h]; split <;> norm_num
  by_cases hh : q < 1
  · let t := (p-q)/(1-q)
    have ht : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have he : q*(1-t)+t = p := by unfold t; field_simp [(sub_pos.mpr hh).ne']; ring
    rw [← he,← union_test hpos]
    refine sum_le_sum fun U _ => mul_le_mul_of_nonneg_left ?_ (ber_nn hq hh.le _)
    conv_lhs => rw [← one_mul (ind _ _), ← ber_sum t V,sum_mul]
    refine sum_le_sum fun W _ => mul_le_mul_of_nonneg_left ?_ (ber_nn ht ht1 _)
    by_cases h : D (U ∪ W)
    · simp [ind,h,hd _ _ subset_union_left h]
    · simp [ind,h]; split <;> norm_num
  · rw [show p = q by linarith]

theorem weak_shatter (h : Weak u k a P T) (ha : 0 ≤ a) (had : a ≤ d) (hd1 : d ≤ 1)
    (hp : 0 ≤ p) (hq : 0 < q) (h1 : q ≤ 1) (hpq : p ≤ q/Fintype.card B)
    (hc : ∀ μ : Sparse.Law (Finset V), Sparse.Avoids μ d u →
      Nonempty (Sparse.Coupling μ q ε)) :
    fail p (Shatter (fun y => 0 < P.wt y) T) ≤ ε + (1-d^k) := by
  refine le_trans (fail_increasing hp hpq (rate_le_one h1 B) _ ?_)
    (shatter_mask (follows_of_sparse h ha had hd1 (fun _ h => h) hc) hq h1)
  intro U W hu hs w
  obtain ⟨y,hy,hw⟩ := hs w
  exact ⟨y,hy,fun i hi => hw i (sdiff_subset_sdiff hu Subset.rfl hi)⟩

theorem maskpost (h : Local G P T) (hG : 0 < G) (hg : G ≤ Fintype.card B)
    (hr : 0 < r) (hr1 : r ≤ 1) (hp : 0 ≤ p) (hpr : p ≤ r)
    (hN : 2 ≤ N) (hn : Fintype.card (V × B) ≤ N^2)
    (hcost : ∀ j : ℕ, k ≤ j →
      4*((Fintype.card B:ℝ)/G)^(u*j) * (1-(1/(Fintype.card B:ℝ))^u)^j ≤ a^j)
    (hw : ∀ (T : Finset V) (Q : Law (V → B)), Weak u k a Q T →
      fail (r*(1-r)+r) (Shatter (fun y => 0 < Q.wt y) T) ≤ ε) :
    fail p (Post N r P T) ≤ 2*ε := by
  obtain ⟨S,hs,hh⟩ := post_delete hr hr1 hr.le hr1 hN hn P T
  have hn' : 2 ≤ (N:ℝ) := by exact_mod_cast hN
  have ht : cut N 6 ≤ ((2:ℝ)^6)⁻¹ :=
    inv_anti₀ (by norm_num : (0:ℝ) < 2^6) (pow_le_pow_left₀ (by norm_num) hn' 6)
  have hs' : 1/2 ≤ mass P.wt S := by linarith
  have hs0 : 0 < mass P.wt S := by linarith
  have he := hw T _ (h.weak hG hg hs' hs0 hcost)
  refine le_trans (fail_increasing hp hpr hr1 _ ?_) (hh.trans
    (mul_le_mul_of_nonneg_left (le_trans ?_ he) (by norm_num)))
  · intro U W hu h E he
    exact h E (he.trans hu)
  · rw [fail_mass,fail_mass]
    have hr' : r*(1-r)+r ≤ 1 := by nlinarith [sq_nonneg (1-r)]
    refine mass_subset (ber_nn (by nlinarith) hr') ?_
    intro U _ hb hsh
    apply hb
    intro w
    obtain ⟨y,hy,hw⟩ := hsh w
    exact ⟨y,(restrict_pos (P := S) P.nn hy).2,hw⟩

end Frag
