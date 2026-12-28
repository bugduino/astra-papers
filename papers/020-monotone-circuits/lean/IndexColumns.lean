import IndexBudget

/-! Column exception cost for a polynomial alphabet. -/
noncomputable section
namespace Comparison.Lifting
open Finset Depth Real
open scoped Classical
variable {m x a z : ℝ} {w k l u J N t b : ℕ}

theorem blocks_fit (hx : 32 ≤ x) (hl : (Frag.rounds N:ℝ)*2^25 ≤ x)
    (hk : k ≤ w) :
    k + ⌈x^6⌉₊ * (w*(1+5*Frag.rounds N)) ≤ ⌊(w:ℝ)*x^8⌋₊ := by
  have hx1 : 1 ≤ x := by linarith
  have hp : 0 < x := by linarith
  have h1 : (⌈x^6⌉₊:ℝ) ≤ 2*x^6 := by
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ x^6),one_le_pow₀ (n := 6) hx1]
  have h2 : (1:ℝ) + 5*(Frag.rounds N:ℝ) ≤ x := by
    linarith [show (1:ℝ) ≤ Frag.rounds N by exact_mod_cast (show 1 ≤ Frag.rounds N from Nat.succ_pos _)]
  have he : 1+2*x^7 ≤ x^8 := by
    rw [pow_succ _ 7]
    nlinarith [one_le_pow₀ (n := 7) hx1]
  apply Nat.le_floor
  push_cast
  calc
    _ ≤ (w:ℝ) + 2*x^6*(w*x) := add_le_add (by exact_mod_cast hk)
      (mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity) (by positivity))
    _ = (w:ℝ)*(1+2*x^7) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

theorem cylinder_budget (hm : 1 < m) (ha : 0 < a) (_ha' : a < 1/8) (_hw : 0 < w)
    (hx : 32 ≤ x) (hb : 2 ≤ b) (_hN : 2 ≤ N) (hm' : m ≤ N)
    (hz : 0 < z) (hz' : z ≤ b/(1+(x^6)⁻¹))
    (hk : k ≤ w) :
    Frag.Budget b z (loss m a w / ((↑(N^2:ℕ)):ℝ)^(2*k))
      (⌈x^6⌉₊ * (w*(1+5*Frag.rounds N))) := by
  have hx0 : 0 < x := by linarith
  have hp : 0 < m := by linarith
  have hb' : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hn : (0:ℝ) < N := by linarith
  have hu : 1+(x^6)⁻¹ ≤ b/z :=
    (le_div_iff₀ hz).mpr (by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp hz')
  have hu' := lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) hu
  have hD : 2 ≤ ((b:ℝ)/z)^⌈x^6⌉₊ := by
    have hh := one_add_mul_le_pow (a := (x^6)⁻¹) (by linarith [show 0 < (x^6)⁻¹ by positivity])
      ⌈x^6⌉₊
    have h1 := mul_le_mul_of_nonneg_right (Nat.le_ceil (x^6))
      (show 0 ≤ (x^6)⁻¹ by positivity)
    rw [mul_inv_cancel₀ (by positivity)] at h1
    exact (le_trans (by linarith) hh).trans (pow_le_pow_left₀ (by positivity) hu _)
  have hδ : 0 < loss m a w := by unfold loss; positivity
  apply Matching.budget_pow hz hb' (by positivity) hu'
  rw [loss,div_eq_mul_inv,← mul_inv,← div_eq_inv_mul,one_le_div (by positivity),pow_mul ((b:ℝ)/z)]
  have hn' : (N:ℝ) ≤ (2:ℝ)^Frag.rounds N := by exact_mod_cast Matching.rounds_upper N
  have he : m^((1-7*a)*w) ≤ (N:ℝ)^w := by
    apply le_trans _ (pow_le_pow_left₀ hp.le hm' w)
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le hm.le (by nlinarith [Nat.cast_nonneg (α := ℝ) w])
  -- The exception tolerance must also pay for log m per occupied slot.
  have he' : ((↑(N^2:ℕ)):ℝ)^(2*k) ≤ (N:ℝ)^(4*w) := by
    rw [Nat.cast_pow,← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (by omega)
  apply (mul_le_mul he he' (by positivity) (by positivity)).trans
  rw [← pow_add]
  apply (pow_le_pow_left₀ hn.le hn' _).trans
  rw [← pow_mul]
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (by nlinarith : Frag.rounds N * (w+4*w) ≤ w*(1+5*Frag.rounds N))).trans
      (pow_le_pow_left₀ (by norm_num) hD _)

theorem index_columns {V B : Type} [DecidableEq V] [DecidableEq B] [Fintype V] [Fintype B]
    [Nonempty B] (S : (V → B) → Prop) (g : (V → B) → ℝ)
    (hm : 1 < m) (ha : 0 < a) (ha' : a < 1/8) (hw : 0 < w)
    (hx : 32 ≤ x) (hb : 2 ≤ Fintype.card B) (hN : 2 ≤ N) (hm' : m ≤ N)
    (hn : Fintype.card (V × B) ≤ N^2) (hl : (Frag.rounds N:ℝ)*2^25 ≤ x)
    (hz : 0 < z) (hz' : z ≤ Fintype.card B/(1+(x^6)⁻¹)) :
    ∃ F, Frag.mass (Law.uniform (V → B)).wt F ≤ loss m a w ∧
      ∀ y, S y → ¬ F y → ∀ C : Finset V, C.card ≤ limit a w →
      Certificate S g z ⌊(w:ℝ)*x^8⌋₊ C y := by
  have hp : 0 < m := by linarith
  have hn0 : 0 < N := by omega
  have hk : limit a w ≤ w := by
    have hh : (limit a w:ℝ) ≤ (1-2*a)*w :=
      Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg _))
    exact_mod_cast (show (limit a w:ℝ) ≤ w by nlinarith [Nat.cast_nonneg (α := ℝ) w])
  have hu := cylinder_budget hm ha ha' hw hx hb hN hm' hz hz' hk
  have hz1 := hz'.trans (div_le_self (by positivity) (le_add_of_nonneg_right (by positivity)))
  have ht : 0 < loss m a w := by unfold loss; positivity
  obtain ⟨F,hF,h⟩ := prepare_columns S g hz hz1 (by positivity) hu
    (by nlinarith : 2 ≤ N^2) hn (limit a w)
  rw [mul_div_cancel₀ _ (by positivity)] at hF
  refine ⟨F,hF,?_⟩
  intro y hy hy' C hc
  obtain ⟨T,P,hc',ht,hs⟩ := h y hy hy' C hc
  exact ⟨T,P,hc',ht.trans (blocks_fit hx hl hk),hs⟩

end Comparison.Lifting
