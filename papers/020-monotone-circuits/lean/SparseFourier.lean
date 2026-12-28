import SparseDual
/-! An elementary finite-cube Parseval identity and the independent-union
channel. No orthonormal-basis or asymptotic assumptions are needed. -/
noncomputable section
namespace Sparse
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {p t r : ℝ}

def bit (p : ℝ) (i : V) (x : Finset V) := if i ∈ x then 1-p else -p

def char (p : ℝ) (D x : Finset V) := ∏ i ∈ D, bit p i x

def moment (p : ℝ) (m : Finset V → ℝ) (D : Finset V) :=
  ∑ x, m x * char p D x

def weight (p : ℝ) := (p*(1-p))⁻¹

omit [Fintype V] in
theorem char_abs (hp : 0 < p) (h1 : p < 1) (D x : Finset V) :
    |char p D x| ≤ 1 := by
  unfold char
  rw [Finset.abs_prod]
  exact prod_le_one (fun _ _ => abs_nonneg _) fun i _ => by
    unfold bit; split <;> rw [abs_le] <;> constructor <;> linarith

theorem char_delta (hp : 0 < p) (h1 : p < 1) (x y : Finset V) :
    (∑ D : Finset V, weight p ^ D.card * char p D x * char p D y) =
      if x = y then (Frag.ber p x)⁻¹ else 0 := by
  let F (i : V) := weight p * bit p i x * bit p i y
  have he : (∑ D : Finset V, weight p ^ D.card * char p D x * char p D y) =
      ∏ i, (F i + 1) := by
    rw [prod_add F (fun _ => 1) univ,powerset_univ]
    simp only [F,char,prod_mul_distrib,prod_const,one_pow,mul_one]
  rw [he]
  have hn := sub_pos.mpr h1
  by_cases h : x = y
  · subst y
    have hh (i : V) : F i + 1 = if i ∈ x then p⁻¹ else (1-p)⁻¹ := by
      unfold F bit weight
      split <;> field_simp [hn.ne'] <;> ring
    simp_rw [hh]
    have hx : univ.filter (fun i => i ∉ x) = univ \ x := by ext; simp
    rw [prod_ite _ _,hx,filter_mem_eq_inter,univ_inter,prod_const,prod_const,
      card_sdiff (subset_univ x),card_univ,if_pos trivial,Frag.ber,mul_inv,inv_pow,inv_pow]
  · rw [if_neg h]
    obtain ⟨i,hi⟩ : ∃ i, ¬ (i ∈ x ↔ i ∈ y) := by
      exact not_forall.mp (fun hh => h (Finset.ext hh))
    refine prod_eq_zero (mem_univ i) ?_
    unfold F weight bit
    by_cases hx : i ∈ x <;> by_cases hy : i ∈ y <;> simp [hx,hy] at hi ⊢ <;> field_simp; ring

/-- Entire squared norm, using the unnormalized centered coordinates. -/
theorem parseval (hp : 0 < p) (h1 : p < 1) (m : Finset V → ℝ) :
    (∑ D : Finset V, weight p ^ D.card * moment p m D ^ 2) =
      ∑ x, m x ^ 2 / Frag.ber p x := by
  let F (D x y : Finset V) :=
    m x * m y * (weight p ^ D.card * char p D x * char p D y)
  calc
    _ = ∑ D, ∑ x, ∑ y, F D x y := by
      refine sum_congr rfl fun D _ => ?_
      unfold moment
      rw [sq,sum_mul,mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum,mul_sum]
      exact sum_congr rfl fun y _ => by unfold F; ring
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      unfold F
      simp only [← mul_sum,char_delta hp h1,mul_ite,mul_zero,Fintype.sum_ite_eq]
      rw [sq,div_eq_mul_inv]

def unionLaw (r : ℝ) (m : Finset V → ℝ) : Law (Finset V) → Prop :=
  fun P => ∀ F, P.E F = ∑ x, m x * ∑ w, Frag.ber r w * F (w ∪ x)

theorem union_exists (hr : 0 < r) (hr' : r < 1) (m : Finset V → ℝ)
    (hn : ∀ x, 0 ≤ m x) (hs : ∑ x, m x = 1) :
    ∃ P, unionLaw r m P :=
  ⟨(Law.ofMass m hn hs).bind fun x => (product V hr hr').map (· ∪ x),fun _ => rfl⟩

theorem union_char (hr : 0 < r) (he : p*(1-r)+r = t) (D x : Finset V) :
    (∑ w, Frag.ber r w * char t D (w ∪ x)) =
      (1-r)^D.card * char p D x := by
  let a := fun _ : V => 1-t
  let b := fun i : V => bit t i x
  have hh (w : Finset V) : char t D (w ∪ x) = ∏ i ∈ D, if i ∈ w then a i else b i :=
    prod_congr rfl fun i _ => by by_cases hi : i ∈ w <;> simp [a,b,bit,hi]
  simp_rw [hh]
  rw [prod_ref hr,← prod_const, char,← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by
    unfold a b bit
    split <;> rw [← he] <;> ring

theorem union_moment (hr : 0 < r) (he : p*(1-r)+r = t)
    {m : Finset V → ℝ} {P : Law (Finset V)} (hu : unionLaw r m P) (D : Finset V) :
    moment t P.mass D = (1-r)^D.card * moment p m D := by
  unfold moment
  rw [← P.expand,hu,mul_sum]
  exact sum_congr rfl fun x _ => by rw [union_char hr he,mul_left_comm]

theorem test_distance {α : Type*} [Fintype α] {m b : α → ℝ} (hb : ∀ i, 0 < b i)
    (hs : ∑ i, b i = 1) (hm : ∑ i, m i = 1) (F : α → ℝ)
    (hf : ∀ i, 0 ≤ F i ∧ F i ≤ 1) :
    ((∑ i, b i * F i) - ∑ i, m i * F i)^2 ≤ (∑ i, m i ^ 2 / b i) - 1 := by
  let f (i) := (b i - m i) / Real.sqrt (b i)
  let g (i) := Real.sqrt (b i) * F i
  have hfg (i) : f i * g i = b i * F i - m i * F i := by
    unfold f g
    rw [← mul_assoc,div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hb _)).ne',sub_mul]
  have hh : (∑ i, g i ^ 2) ≤ 1 := by
    rw [← hs]
    refine sum_le_sum fun i _ => ?_
    unfold g
    rw [mul_pow,Real.sq_sqrt (hb _).le]
    exact mul_le_of_le_one_right (hb _).le (pow_le_one₀ (hf i).1 (hf i).2)
  have he : (∑ i, f i ^ 2) = (∑ i, m i ^ 2 / b i) - 1 := by
    have he' (i) : f i ^ 2 = m i ^ 2 / b i + b i - 2*m i := by
      unfold f
      rw [div_pow,Real.sq_sqrt (hb _).le]
      field_simp [(hb i).ne']
      ring
    simp only [he',sum_sub_distrib,sum_add_distrib,← mul_sum,hm,hs]
    ring
  have h := sum_mul_sq_le_sq_mul_sq univ f g
  simp only [hfg,sum_sub_distrib] at h
  rw [← he]
  exact h.trans (mul_le_of_le_one_right (sum_nonneg fun _ _ => sq_nonneg _) hh)

end Sparse
