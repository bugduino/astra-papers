import MatchBudgets
import MatchingLimit

/-! Witnesses for all the finite-parameter inequalities used in Section 9. -/
noncomputable section
namespace Comparison.Matching
open Finset Frag
open scoped Classical
variable {x J k M b D : ℕ} {R A z : ℝ}

theorem scaled_rates (hx : 32 ≤ x) (hk : 0 < k) :
    Mixed.Rates k ((k:ℝ)*x^32/8) ((k*x^32/8)/(↑(k*x:ℕ):ℝ)) (((x:ℝ)^3)⁻¹) (1/128) := by
  have hx1 : (32:ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0:ℝ) < x := by linarith
  refine ⟨hk,by positivity,by positivity,by positivity,
    inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)),by norm_num,by norm_num,?_,?_⟩
  · have hh : (1024000:ℝ) ≤ (x:ℝ)^26 := by
      exact le_trans (by norm_num : (1024000:ℝ) ≤ 32^26)
        (pow_le_pow_left₀ (by norm_num) hx1 _)
    field_simp
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ (k:ℝ) * x^6 by positivity)]
  · have hh : (1024000:ℝ) ≤ (x:ℝ)^28 := by
      exact le_trans (by norm_num : (1024000:ℝ) ≤ 32^28)
        (pow_le_pow_left₀ (by norm_num) hx1 _)
    push_cast
    field_simp
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ (k:ℝ) * x^4 by positivity)]

variable {V E X B L : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype X]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype L]
  {G : Graph V E} {row : X → Finset E} {Y : (V → B) → Prop} {o : B} {π : Law X}

/-- Compared with the selected column half, the starting domain may have
lost a further factor just below two. -/
def Supply (V B : Type) [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
    (o : B) (p z : ℝ) :=
  ∀ (T : Finset V) (y : V → B) (Q : Law (V → B)), Fixed Q T y → Pattern z Q T →
    ∀ U, 6/25 ≤ mass Q.wt U →
      1/5 ≤ ∑ W : Finset V, ber p W * mass (ber p)
        (fun Z => ∃ y', 0 < Q.wt y' ∧ U y' ∧
          Labels o (T \ Hits o y) (T ∩ Hits o y) (W ∪ Z) y')

omit [Nonempty B] in
lemma Supply.columns {p : ℝ} (h : Supply V B o p z) : ColumnInput V B o p z :=
  fun T y Q hf hp U hu => h T y Q hf hp U (le_trans (by norm_num) hu)

lemma Supply.root {p : ℝ} (h : Supply V B o p z) (hp : 0 < p) (hp' : p ≤ 1) (hz : 0 < z)
    (hz' : z ≤ Fintype.card B)
    (U : (V → B) → Prop) (hu : 49/100 ≤ mass (Law.uniform (V → B)).wt U) :
    Admits ((Law.uniform (V → B)).cut (lt_of_lt_of_le (by norm_num) hu)) o ∅ ∅ p := by
  let Q := Law.uniform (V → B)
  have hu0 : 0 < mass Q.wt U := lt_of_lt_of_le (by norm_num) hu
  have hh : Cap z Q.wt pointers := cap_mono pointer_cap hz hz'
  have pat : Pattern z Q ∅ := by
    intro C _ w
    have hc := cap_mass hh (record C w)
    simpa only [record_iff,card_record] using hc
  intro T ht
  change 1/2 ≤ mass (restrict Q.wt U) T at ht
  rw [restrict_mass, le_div_iff₀ hu0] at ht
  let y : V → B := fun _ => o
  have hl := h ∅ y Q (by simp [Fixed]) pat (fun w => U w ∧ T w) (by linarith)
  simp only [empty_sdiff,empty_inter] at hl
  apply hl.trans
  refine sum_le_sum fun W _ => mul_le_mul_of_nonneg_left (mass_subset (ber_nn hp.le hp') ?_)
    (ber_nn hp.le hp' _)
  rintro Z _ ⟨w,hw,⟨hw',hw''⟩,he⟩
  refine ⟨w,?_,hw'',he⟩
  change 0 < restrict Q.wt U w
  rw [Frag.restrict,if_pos hw']
  exact div_pos hw hu0

theorem scaled_inputs (hG : ∀ i, DisjointEdges G (row i)) (hc : Cap R π.wt row)
    (hx : 32 ≤ x) (hJ : x^2 ≤ J) (hk : k = 8*J*x^24)
    (hm : Fintype.card E ≤ M) (hM : 2 ≤ M) (hb : Fintype.card (V × B) ≤ M)
    (hl : rounds M * 2^24 ≤ x) (hd : 2 + D*(1+4*rounds M) ≤ x)
    (hR : (k:ℝ)*x^40 ≤ R) (hk' : k ≤ M)
    (hz : 0 < z) (hz' : z < Fintype.card B) (hD : 2 ≤ ((Fintype.card B:ℝ)/z)^D)
    (hs : Supply V B o ((x:ℝ)^2)⁻¹ z) :
    Inputs G row π o (k*x^40) (k*x^36) (k*x^32/8) ((x^2:ℝ)⁻¹) ((k*x^34:ℝ)⁻¹)
      ((k*x^35:ℝ)⁻¹) ((x^3:ℝ)⁻¹) z (tiny k) M (k*x) k := by
  have hx0 : 0 < x := by omega
  have hj : 0 < J := by nlinarith
  have hk0 : 0 < k := by rw [hk]; positivity
  have hx1 : (32:ℝ) ≤ x := by exact_mod_cast hx
  have hx2 : (1:ℝ) ≤ x := by linarith
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk0
  have hlog : rounds M ≤ x := by omega
  have hc' := cap_mono hc (by positivity) hR
  have h1 : (32:ℝ) ≤ (x:ℝ)^2 := hx1.trans (by simpa using pow_le_pow_right₀ hx2 (by decide : 1 ≤ 2))
  have h2 : ((x:ℝ)^2)⁻¹ ≤ 1/2 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have he (l : ℕ) (h : 2 ≤ l) : (32:ℝ) ≤ (k:ℝ)*x^l :=
    (h1.trans (pow_le_pow_right₀ hx2 h)).trans (le_mul_of_one_le_left (by positivity) hk1)
  have hxk : (rounds k:ℝ) ≤ x := by
    exact_mod_cast (show rounds k ≤ x from
      (Nat.add_le_add_right (Nat.log_mono_right hk') 1).trans hlog)
  refine ⟨hG,hc',hm,?_,?_,by positivity,h2,by positivity,?_,?_,scaled_rates hx hk0,?_,
    by positivity,by positivity,?_,?_,?_,?_,hs.columns,hs.root (by positivity) (by linarith)
    hz hz'.le,fun S f => row_bound S f hx hJ hk hM hm hlog hl hc',?_⟩
  · have hh : 2*(x:ℝ)^32 ≤ (x:ℝ)^40 := by
      calc
        _ ≤ (x:ℝ)^2*x^32 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (x:ℝ)^34 := by ring
        _ ≤ _ := pow_le_pow_right₀ hx2 (by decide)
    linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) k)]
  · linarith [he 32 (by decide)]
  · exact inv_le_one_of_one_le₀ (by linarith [he 34 (by decide)])
  · rw [← div_eq_inv_mul,div_le_one (by positivity)]
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx2 (show 32 ≤ 34 by decide))
      (Nat.cast_nonneg (α := ℝ) k)]
  · rw [← div_eq_mul_inv,← one_div ((x:ℝ)^2),div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hxk (show (0:ℝ) ≤ x^2 by positivity)]
  · exact inv_lt_one_of_one_lt₀ (by linarith [he 35 (by decide)])
  · push_cast
    rw [← div_eq_inv_mul,← one_div ((x:ℝ)^2),div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx2 (show 3 ≤ 35 by decide))
      (Nat.cast_nonneg (α := ℝ) k)]
  · rw [mul_assoc,← div_eq_inv_mul,← mul_div_assoc,← one_div ((x:ℝ)^2),
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hx1 (show (0:ℝ) ≤ k*x^34 by positivity),
      show (0:ℝ) ≤ k*x^34 by positivity]
  · have hh : (rounds M:ℝ) * 2^24 ≤ x := by exact_mod_cast hl
    apply hh.trans
    rw [← div_eq_inv_mul,le_div_iff₀ (by positivity)]
    exact le_of_eq (by ring)
  · intro S g
    have hm' : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    obtain ⟨F,hF,h⟩ := prepare_columns S g hz hz'.le (div_pos (tiny_pos _) (by positivity))
      (col_budget hM hd hz hz' hD k) hM hb (2*k)
    rw [mul_div_cancel₀ _ (by positivity)] at hF
    have heq : 2*k+k*(x-2) = k*x := by
      rw [Nat.mul_sub, mul_comm 2]
      exact Nat.add_sub_of_le (Nat.mul_le_mul_left k (by omega))
    rw [heq] at h
    exact ⟨F,hF,h⟩

end Comparison.Matching
