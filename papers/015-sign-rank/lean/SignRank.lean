import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section
namespace SignRank
open Finset Matrix Module
open scoped Classical RealInnerProductSpace
variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Coordinate energy of a vector over the real numbers. -/
theorem energy (x : EuclideanSpace ℝ ι) :
    (∑ i, (x i)^2) = ‖x‖^2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp [sq]

/-- At least one row has small leverage relative to its diagonal entry. -/
theorem small_diagonal [Nonempty ι] (H : Matrix ι ι ℝ) :
    ∃ i, (Fintype.card ι : ℝ) * (H i i)^2 ≤ (H.rank : ℝ) * ∑ j, (H i j)^2 := by
  let e := (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm
  let S := Submodule.span ℝ (Set.range H.row)
  let V : Submodule ℝ (EuclideanSpace ℝ ι) := S.map e.toLinearMap
  have hd : finrank ℝ V = H.rank := by
    rw [Matrix.rank_eq_finrank_span_row]
    exact (Submodule.equivMapOfInjective e.toLinearMap e.injective S).finrank_eq.symm
  let b := stdOrthonormalBasis ℝ V
  let u := fun (i : ι) k => (b k).val i
  have hs : ∑ i, ∑ k, (u i k)^2 = (H.rank : ℝ) := by
    rw [sum_comm]
    have ht (k : Fin (finrank ℝ V)) : ∑ i, (u i k)^2 = 1 := by
      change ∑ i, ((b k).val i)^2 = 1
      rw [energy]
      change ‖b k‖ ^ 2 = 1
      rw [b.orthonormal.1 k, one_pow]
    simp_rw [ht]
    simp [hd]
  have hc : ∑ i, (Fintype.card ι : ℝ) * (∑ k, (u i k)^2) ≤ ∑ _i : ι, (H.rank : ℝ) := by
    rw [← mul_sum, hs]
    simp
  obtain ⟨i, _, hi⟩ := Finset.exists_le_of_sum_le univ_nonempty hc
  refine ⟨i, ?_⟩
  let v : V := ⟨e (H.row i), H.row i, Submodule.subset_span (Set.mem_range_self i), rfl⟩
  let ev : V →ₗ[ℝ] ℝ := (LinearMap.proj i).comp (e.symm.toLinearMap.comp V.subtype)
  have he : ∑ k, (b.repr v k) * u i k = H i i := by
    have h := congrArg ev (b.sum_repr v)
    rw [map_sum] at h
    simp only [map_smul, smul_eq_mul] at h
    exact h
  have hv : ∑ k, (b.repr v k)^2 = ∑ j, (H i j)^2 := by
    rw [energy, LinearIsometryEquiv.norm_map]
    exact (energy v.val).symm
  have h := sum_mul_sq_le_sq_mul_sq univ (fun k => b.repr v k) (u i)
  rw [he, hv, mul_comm (∑ j, (H i j)^2)] at h
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (Fintype.card ι))
    _ = _ := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hi (sum_nonneg fun j _ => sq_nonneg (H i j))

/-- Weighted Jensen, with an absolute mass bound on each column. -/
theorem weighted (f q : κ → ℝ) (C : ℝ) (p : ℕ)
    (hs : ∑ x, |f x| = 1) (hm : ∀ x, |f x| ≤ C) :
    (∑ x, f x * q x)^(2*p) ≤ C * ∑ x, (q x)^(2*p) := by
  have he : Even (2*p) := even_two_mul p
  calc
    _ = |∑ x, f x * q x|^(2*p) := (he.pow_abs _).symm
    _ ≤ (∑ x, |f x| * |q x|)^(2*p) := by
      apply pow_le_pow_left₀ (abs_nonneg _)
      simpa only [abs_mul] using abs_sum_le_sum_abs (fun x => f x * q x) univ
    _ ≤ ∑ x, |f x| * |q x|^(2*p) :=
      Real.pow_arith_mean_le_arith_mean_pow univ _ _ (fun x _ => abs_nonneg _) hs
        (fun x _ => abs_nonneg _) _
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro x _
      rw [he.pow_abs]
      exact mul_le_mul_of_nonneg_right (hm x) (he.pow_nonneg _)


/-- K bounds the squared 2-to-2p norm with uniform probability on columns. -/
def Moment (B : Matrix ι κ ℝ) (p : ℕ) (K : ℝ) : Prop :=
  ∀ z : ι → ℝ, (∑ x, (∑ j, B j x * z j) ^ (2*p)) ≤
    (Fintype.card κ : ℝ) * (K * ∑ j, (z j)^2)^p

/-- Duality calculation, expressed with integer powers and no roots. -/
theorem row_moment [Nonempty κ] (B : Matrix ι κ ℝ) (p : ℕ)
    (K D : ℝ) (hK : 0 ≤ K) (hD : 0 ≤ D) (hm : Moment B p K) (f : κ → ℝ)
    (hs : ∑ x, |f x| = 1) (hc : ∀ x, |f x| ≤ D / Fintype.card κ) :
    (∑ j, (∑ x, f x * B j x)^2)^p ≤ D * K^p := by
  let z := fun j => ∑ x, f x * B j x
  let q := fun x => ∑ j, B j x * z j
  let L := ∑ j, (z j)^2
  have he : ∑ x, f x * q x = L := by
    simp only [q, mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp_rw [← sum_mul]
    simp only [L, z, sq]
  have hcard : (0 : ℝ) < Fintype.card κ := by positivity
  have ht : L^p * L^p ≤ D * K^p * L^p := by
    calc
      _ = (∑ x, f x * q x)^(2*p) := by rw [he, two_mul, pow_add]
      _ ≤ _ := weighted f q _ p hs hc
      _ ≤ D / Fintype.card κ * (Fintype.card κ * (K * L)^p) :=
        mul_le_mul_of_nonneg_left (hm z) (div_nonneg hD hcard.le)
      _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ hcard.ne', mul_pow, mul_assoc]
  have hn : 0 ≤ L := sum_nonneg fun _ _ => sq_nonneg _
  change L^p ≤ _
  rcases (pow_nonneg hn p).eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg hD (by positivity)
  · exact le_of_mul_le_mul_right ht h

/-- The higher-moment inequality for any normalized, capped signed realization.
No rank, leverage, diagonal or operator estimate on F times B-transpose is assumed. -/
theorem balanced_bound [Nonempty ι] [Nonempty κ] (F B : Matrix ι κ ℝ)
    (p : ℕ) (K D g : ℝ) (hK : 0 ≤ K) (hD : 0 ≤ D) (hg : 0 ≤ g)
    (hm : Moment B p K) (hs : ∀ i, ∑ x, |F i x| = 1)
    (hc : ∀ i x, |F i x| ≤ D / Fintype.card κ)
    (ha : ∀ i x, g * |F i x| ≤ F i x * B i x) :
    ((Fintype.card ι : ℝ) * g^2)^p ≤ D * (K * (F.rank : ℝ))^p := by
  let H := F * Bᵀ
  obtain ⟨i, hi⟩ := small_diagonal H
  have ht : g ≤ H i i := by
    calc
      _ = ∑ x, g * |F i x| := by rw [← mul_sum, hs, mul_one]
      _ ≤ ∑ x, F i x * B i x := sum_le_sum fun x _ => ha i x
      _ = _ := by simp [H, Matrix.mul_apply]
  have hr : (H.rank : ℝ) ≤ (F.rank : ℝ) := by
    exact_mod_cast Matrix.rank_mul_le_left F Bᵀ
  have hz : (∑ j, (H i j)^2)^p ≤ D * K^p := by
    simpa only [H, Matrix.mul_apply, transpose_apply] using
      row_moment B p K D hK hD hm (F i) (hs i) (hc i)
  have hl : (Fintype.card ι : ℝ) * g^2 ≤ (F.rank : ℝ) * ∑ j, (H i j)^2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg ht 2) (Nat.cast_nonneg _)).trans
      (hi.trans (mul_le_mul_of_nonneg_right hr (sum_nonneg fun _ _ => sq_nonneg _)))
  calc
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hl p
    _ = _ := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hz (pow_nonneg (Nat.cast_nonneg F.rank) p)
    _ = _ := by rw [mul_pow]; ring


/-- A nonzero entry prevents rank zero. -/
theorem rank_positive (A : Matrix ι κ ℝ) (i : ι) (x : κ) (h : A i x ≠ 0) :
    0 < A.rank := by
  rw [A.rank_eq_finrank_span_row, Module.finrank_pos_iff]
  let S := Submodule.span ℝ (Set.range A.row)
  let a : S := ⟨A.row i, Submodule.subset_span (Set.mem_range_self i)⟩
  exact ⟨a, 0, fun he => h (congrArg (fun z : S => z.val x) he)⟩

/-- At least one column has all entries at most rank / number of columns.
Select the largest entry in each column and divide by it before applying small_diagonal. -/
theorem quiet_column [Nonempty ι] [Nonempty κ] (F : Matrix ι κ ℝ)
    (hs : ∀ i, ∑ x, |F i x| = 1) (hn : ∀ i x, F i x ≠ 0) :
    ∃ x, ∀ i, |F i x| ≤ (F.rank : ℝ) / Fintype.card κ := by
  by_contra! h
  have hm : (0 : ℝ) < Fintype.card κ := by positivity
  have hex (x : κ) : ∃ i, ∀ a, |F a x| ≤ |F i x| := by
    obtain ⟨i, _, hi⟩ := exists_max_image univ (fun i => |F i x|) univ_nonempty
    exact ⟨i, fun a => hi a (mem_univ _)⟩
  choose f hf using hex
  let d := fun x => F (f x) x
  have hd (x) : 0 < |d x| := abs_pos.mpr (hn _ _)
  have hc (x) : (F.rank : ℝ) < (Fintype.card κ : ℝ) * |d x| := by
    obtain ⟨a, ha⟩ := h x
    exact (div_lt_iff₀' hm).mp (ha.trans_le (hf x a))
  let G := F.submatrix f id
  have hr : G.rank ≤ F.rank := by
    rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
    apply Submodule.finrank_mono
    apply Submodule.span_mono
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, rfl⟩
  let H := G * Matrix.diagonal (fun x => (d x)⁻¹)
  have he (x y) : H x y = F (f x) y / d y := by
    simp [H, Matrix.mul_diagonal, G, div_eq_mul_inv]
  obtain ⟨x, hx⟩ := small_diagonal H
  have heq : H x x = 1 := by rw [he]; exact div_self (hn _ _)
  rw [heq, one_pow, mul_one] at hx
  have ht : (H.rank : ℝ) ≤ (F.rank : ℝ) := by
    exact_mod_cast (Matrix.rank_mul_le_left G (Matrix.diagonal (fun x => (d x)⁻¹))).trans hr
  have hh (y) : (H.rank : ℝ) * (H x y)^2 < Fintype.card κ * |F (f x) y| := by
    have hu : |H x y| ≤ 1 := by
      rw [he, abs_div]
      exact (div_le_one (hd y)).mpr (hf y _)
    have hp : 0 < |H x y| := abs_pos.mpr (by rw [he]; exact div_ne_zero (hn _ _) (hn _ _))
    calc
      _ = (H.rank : ℝ) * (|H x y| * |H x y|) := by rw [← sq, sq_abs]
      _ ≤ (H.rank : ℝ) * |H x y| :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hp.le hu) (by positivity)
      _ < (Fintype.card κ : ℝ) * |d y| * |H x y| :=
        mul_lt_mul_of_pos_right (ht.trans_lt (hc y)) hp
      _ = _ := by rw [he, abs_div, mul_assoc, mul_div_cancel₀ _ (hd y).ne']
  have hl := sum_lt_sum_of_nonempty univ_nonempty (fun y _ => hh y)
  rw [← mul_sum, ← mul_sum, hs, mul_one] at hl
  exact (not_lt_of_ge hx) hl

def mass (A : Matrix ι κ ℝ) (w : κ → ℝ) (i : ι) : ℝ := ∑ x, |A i x| * w x

def scaled (A : Matrix ι κ ℝ) (w : κ → ℝ) :=
  Matrix.diagonal (fun i => (mass A w i)⁻¹) * A * Matrix.diagonal w

theorem scaled_entry (A : Matrix ι κ ℝ) (w : κ → ℝ) (i : ι) (x : κ) :
    scaled A w i x = A i x * w x / mass A w i := by
  rw [scaled, Matrix.mul_diagonal, Matrix.diagonal_mul, div_eq_mul_inv]
  ring

theorem scaled_rank (A : Matrix ι κ ℝ) (w : κ → ℝ) : (scaled A w).rank ≤ A.rank :=
  (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

omit [Fintype ι] in
theorem mass_pos [Nonempty κ] (A : Matrix ι κ ℝ) (ha : ∀ i x, A i x ≠ 0)
    (w : κ → ℝ) (hw : ∀ x, 0 < w x) (i : ι) : 0 < mass A w i :=
  sum_pos (fun x _ => mul_pos (abs_pos.mpr (ha i x)) (hw x)) univ_nonempty

theorem scaled_abs [Nonempty κ] (A : Matrix ι κ ℝ) (ha : ∀ i x, A i x ≠ 0)
    (w : κ → ℝ) (hw : ∀ x, 0 < w x) (i : ι) (x : κ) :
    |scaled A w i x| = |A i x| * w x / mass A w i := by
  rw [scaled_entry, abs_div, abs_mul, abs_of_pos (hw x), abs_of_pos (mass_pos A ha w hw i)]

theorem scaled_sum [Nonempty κ] (A : Matrix ι κ ℝ) (ha : ∀ i x, A i x ≠ 0)
    (w : κ → ℝ) (hw : ∀ x, 0 < w x) (i : ι) : ∑ x, |scaled A w i x| = 1 := by
  simp_rw [scaled_abs A ha w hw]
  rw [← sum_div]
  exact div_self (mass_pos A ha w hw i).ne'

/-- Minimize the sum of column weights in the closed set where some weight
is one and every decreased weight has a witness reaching c. -/
theorem minimize [Nonempty κ] (A : Matrix ι κ ℝ) (c : ℝ) :
    ∃ w ∈ Set.Icc (0 : κ → ℝ) 1, (∃ x, w x = 1) ∧
      (∀ x, w x = 1 ∨ ∃ i, c * mass A w i ≤ |A i x| * w x) ∧
      ∀ v ∈ Set.Icc (0 : κ → ℝ) 1, (∃ x, v x = 1) →
      (∀ x, v x = 1 ∨ ∃ i, c * mass A v i ≤ |A i x| * v x) →
      ∑ x, w x ≤ ∑ x, v x := by
  let S := {w : κ → ℝ | ∃ x, w x = 1}
  let U := {w : κ → ℝ | ∀ x, w x = 1 ∨ ∃ i, c * mass A w i ≤ |A i x| * w x}
  have hS : IsClosed S := by
    unfold S
    rw [Set.setOf_exists]
    exact isClosed_iUnion_of_finite fun x => isClosed_eq (continuous_apply x) continuous_const
  have hU : IsClosed U := by
    unfold U
    rw [Set.setOf_forall]
    apply isClosed_iInter
    intro x
    rw [Set.setOf_or, Set.setOf_exists]
    apply (isClosed_eq (continuous_apply x) continuous_const).union
    apply isClosed_iUnion_of_finite
    intro i
    exact isClosed_le (continuous_const.mul
      (continuous_finset_sum _ (fun j _ => continuous_const.mul (continuous_apply j))))
      (continuous_const.mul (continuous_apply x))
  have hcomp : IsCompact (Set.Icc (0 : κ → ℝ) 1 ∩ (S ∩ U)) :=
    isCompact_Icc.inter_right (hS.inter hU)
  obtain ⟨x⟩ := ‹Nonempty κ›
  have hne : (Set.Icc (0 : κ → ℝ) 1 ∩ (S ∩ U)).Nonempty :=
    ⟨1, ⟨fun _ => zero_le_one, le_rfl⟩, ⟨x, rfl⟩, fun _ => Or.inl rfl⟩
  obtain ⟨w, ⟨hw, h1, h2⟩, hmin⟩ := hcomp.exists_isMinOn hne
    (continuous_finset_sum univ (fun j _ => continuous_apply j)).continuousOn
  exact ⟨w, hw, h1, h2, fun _ a b d => hmin ⟨a,b,d⟩⟩


/-- For strict signs diagonal scaling gives absolute row sums one
and entry cap rank(A) / number of columns. -/
theorem balance [Nonempty ι] [Nonempty κ] (A : Matrix ι κ ℝ)
    (ha : ∀ i x, A i x ≠ 0) :
    ∃ w : κ → ℝ, (∀ x, 0 < w x) ∧
      ∀ i x, |scaled A w i x| ≤ (A.rank : ℝ) / Fintype.card κ := by
  let c : ℝ := (A.rank : ℝ) / Fintype.card κ
  have hc : 0 < c := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨x⟩ := ‹Nonempty κ›
    exact div_pos (Nat.cast_pos.mpr (rank_positive A i x (ha i x))) (by positivity)
  obtain ⟨w, hw, h1, hmark, hmin⟩ := minimize A c
  have hmass (i) : 0 < mass A w i := by
    obtain ⟨x, hx⟩ := h1
    apply sum_pos'
    · exact fun y _ => mul_nonneg (abs_nonneg _) (hw.1 y)
    · exact ⟨x, mem_univ _, mul_pos (abs_pos.mpr (ha i x)) (hx.symm ▸ zero_lt_one)⟩
  have hp (x) : 0 < w x := by
    rcases hmark x with hx | ⟨i, hi⟩
    · exact hx.symm ▸ zero_lt_one
    · exact pos_of_mul_pos_right ((mul_pos hc (hmass i)).trans_le hi) (abs_nonneg _)
  refine ⟨w, hp, ?_⟩
  intro i x
  rw [scaled_abs A ha w hp]
  apply (div_le_iff₀ (hmass i)).mpr
  by_contra! h
  have hlt : c * mass A w i / |A i x| < w x := (div_lt_iff₀' (abs_pos.mpr (ha i x))).mpr h
  obtain ⟨u, hlu, hup⟩ := exists_between hlt
  let v : κ → ℝ := Function.update w x u
  have hvx : v x = u := Function.update_self _ _ _
  have hvw (y) : v y ≤ w y := by
    by_cases hxy : y = x
    · subst y; exact hvx.trans_le hup.le
    · exact (Function.update_of_ne hxy u w).le
  have hv (y) : 0 < v y := by
    by_cases hxy : y = x
    · subst y; rw [hvx]
      exact (div_pos (mul_pos hc (hmass i)) (abs_pos.mpr (ha _ _))).trans hlu
    · simpa only [v, Function.update_of_ne hxy] using hp y
  have hdec (j) : mass A v j < mass A w j := by
    apply sum_lt_sum
    · exact fun y _ => mul_le_mul_of_nonneg_left (hvw y) (abs_nonneg _)
    · exact ⟨x, mem_univ _, mul_lt_mul_of_pos_left (hvx.trans_lt hup) (abs_pos.mpr (ha _ _))⟩
  have hnew (y) : v y = 1 ∨ ∃ j, c * mass A v j < |A j y| * v y := by
    by_cases hxy : y = x
    · subst y
      right
      refine ⟨i, ?_⟩
      rw [hvx]
      exact (mul_lt_mul_of_pos_left (hdec i) hc).trans
        ((div_lt_iff₀' (abs_pos.mpr (ha i x))).mp hlu)
    · rw [show v y = w y from Function.update_of_ne hxy u w]
      rcases hmark y with hy | ⟨j,hj⟩
      · exact Or.inl hy
      · exact Or.inr ⟨j,(mul_lt_mul_of_pos_left (hdec j) hc).trans_le hj⟩
  have hne (j y) : scaled A v j y ≠ 0 := by
    rw [scaled_entry]
    exact div_ne_zero (mul_ne_zero (ha _ _) (hv y).ne') (mass_pos A ha v hv j).ne'
  obtain ⟨y, hy⟩ := quiet_column (scaled A v) (scaled_sum A ha v hv) hne
  have hanchor : v y = 1 := by
    rcases hnew y with hy' | ⟨j,hj⟩
    · exact hy'
    · have hsmall : |scaled A v j y| ≤ c :=
        (hy j).trans (div_le_div_of_nonneg_right
          (Nat.cast_le.mpr (scaled_rank A v)) (by positivity))
      rw [scaled_abs A ha v hv] at hsmall
      exact False.elim (not_lt_of_ge ((div_le_iff₀ (mass_pos A ha v hv j)).mp hsmall) hj)
  have he := hmin v ⟨fun z => (hv z).le, fun z => (hvw z).trans (hw.2 z)⟩
    ⟨y,hanchor⟩ (fun z => (hnew z).imp_right (fun ⟨j,hj⟩ => ⟨j,hj.le⟩))
  exact not_lt_of_ge he (sum_lt_sum (fun z _ => hvw z) ⟨x, mem_univ _, hvx.trans_lt hup⟩)

/-- The general strict-sign moment bound, with no scaling hypothesis. -/
theorem strict_moment [Nonempty ι] [Nonempty κ] (A B : Matrix ι κ ℝ)
    (p : ℕ) (K g : ℝ) (hK : 0 ≤ K) (hg : 0 ≤ g) (hm : Moment B p K)
    (hn : ∀ i x, A i x ≠ 0) (ha : ∀ i x, g * |A i x| ≤ A i x * B i x) :
    ((Fintype.card ι : ℝ) * g^2)^p ≤ (A.rank : ℝ) * (K * (A.rank : ℝ))^p := by
  obtain ⟨w,hw,hc⟩ := balance A hn
  have hh (i x) : g * |scaled A w i x| ≤ scaled A w i x * B i x := by
    rw [scaled_abs A hn w hw, scaled_entry, ← mul_div_assoc, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (mass_pos A hn w hw i).le
    rw [← mul_assoc, mul_right_comm (A i x)]
    exact mul_le_mul_of_nonneg_right (ha i x) (hw x).le
  have h := balanced_bound (scaled A w) B p K (A.rank : ℝ) g hK (Nat.cast_nonneg _) hg
    hm (scaled_sum A hn w hw) hc hh
  exact h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (scaled_rank A w)) hK) p) (Nat.cast_nonneg _))


/-- With the specific squared-moment coefficient used for a pattern table,
the conclusion takes this integral-power form. The moment input is explicit. -/
theorem lift_from_moment [Nonempty ι] [Nonempty κ] (A B : Matrix ι κ ℝ)
    (p d : ℕ) (T a g : ℝ) (hT : 0 < T) (haa : 0 ≤ a) (hg : 0 ≤ g)
    (hm : Moment B p ((Fintype.card ι : ℝ) * (a / T)^d))
    (hn : ∀ i x, A i x ≠ 0) (ha : ∀ i x, g * |A i x| ≤ A i x * B i x) :
    (g^2 * T^d)^p ≤ (A.rank : ℝ)^(p+1) * (a^d)^p := by
  have h := strict_moment A B p _ g (by positivity) hg hm hn ha
  have hM : 0 < (Fintype.card ι : ℝ)^p := by positivity
  apply le_of_mul_le_mul_left _ hM
  have ht := mul_le_mul_of_nonneg_right h (show 0 ≤ (T^d)^p by positivity)
  rw [div_pow] at ht
  simp only [mul_pow, div_pow] at ht
  rw [mul_pow, pow_succ]
  convert ht using 1
  · rw [mul_pow]; ring
  · field_simp
    ring

omit [Fintype ι] in
/-- The factor for each fiber in the Fourier transform. -/
theorem fiber_square (J : Finset ι) (v : ι → ℝ) :
    (∑ i ∈ J, v i)^2 ≤ (J.card : ℝ) * ∑ i ∈ J, (v i)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq J (fun _ => (1 : ℝ)) v

/-- Concentration of a transformed block, assuming the explicit fiber sizes.
Only the assignment of indices to fibers is needed. -/
theorem fiber_energy (π : ι → κ) (v : ι → ℝ) (L : ℕ)
    (hL : ∀ j, (univ.filter fun i => π i = j).card = L) :
    (∑ j, (∑ i ∈ univ.filter (fun i => π i = j), v i)^2) ≤
      (L : ℝ) * ∑ i, (v i)^2 := by
  calc
    _ ≤ ∑ j, (L : ℝ) * ∑ i ∈ univ.filter (fun i => π i = j), (v i)^2 := by
      apply sum_le_sum
      intro j _
      rw [← hL j]
      exact fiber_square _ _
    _ = _ := by
      rw [← mul_sum]
      congr 1
      simp_rw [sum_filter]
      rw [sum_comm]
      simp

theorem weighted_level (d l : ℕ) (a T c : ℝ) (hd : d ≤ l) (ha : 0 ≤ a) (hT : 0 < T)
    (hat : a ≤ T) (hc : |c| ≤ 1) :
    c^2 * (a/T)^l ≤ (a/T)^d := by
  have h : 0 ≤ a/T := div_nonneg ha hT.le
  have hc' : c^2 ≤ 1 := by
    simpa only [one_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg c) hc 2
  exact (mul_le_of_le_one_left (pow_nonneg h _) hc').trans
    (pow_le_pow_of_le_one h ((div_le_one hT).mpr hat) hd)

#print axioms energy
#print axioms small_diagonal
#print axioms weighted
#print axioms row_moment
#print axioms balanced_bound
#print axioms rank_positive
#print axioms quiet_column
#print axioms scaled_entry
#print axioms scaled_rank
#print axioms mass_pos
#print axioms scaled_abs
#print axioms scaled_sum
#print axioms minimize
#print axioms balance
#print axioms strict_moment
#print axioms lift_from_moment
#print axioms fiber_square
#print axioms fiber_energy
#print axioms weighted_level

end SignRank
end
