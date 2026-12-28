import SparseHalf
/-! Realizing the observation as an actual subset of the original word,
and transporting both outputs back to the original marginal. -/
noncomputable section
namespace Sparse
open Finset
variable {V Ω : Type*} [Fintype V] [DecidableEq V] {p t q : ℝ} {μ : Law (Finset V)}


/-- An exact product coupling and its one-sided error. -/
structure Coupling (μ : Law (Finset V)) (q err : ℝ) where
  m : Matrix V
  nn : ∀ y x, 0 ≤ m y x
  row : ∀ y, ∑ x, m y x = μ.mass y
  product : ∀ x, col m x = Frag.ber q x
  error : (∑ y, ∑ x, m y x * lost y x) ≤ err

def matrix (P : Law Ω) (Y X : Ω → Finset V) : Matrix V :=
  fun y x => (P.map (fun i => (Y i,X i))).mass (y,x)

omit [DecidableEq V] in
theorem matrix_sum (P : Law Ω) (Y X : Ω → Finset V) (F : Finset V → Finset V → ℝ) :
    P.E (fun i => F (Y i) (X i)) = ∑ y, ∑ x, matrix P Y X y x * F y x := by
  have hh := P.map_integral (fun i => (Y i,X i)) (fun s => F s.1 s.2)
  rw [Fintype.sum_prod_type] at hh
  exact hh

theorem matrix_row (P : Law Ω) (Y X : Ω → Finset V) (y : Finset V) :
    ∑ x, matrix P Y X y x = (P.map Y).mass y := by
  have h := matrix_sum P Y X (fun t _ => if t = y then 1 else 0)
  rw [show (∑ t, ∑ x, matrix P Y X t x * (if t = y then 1 else 0)) =
    ∑ x, matrix P Y X y x by rw [sum_comm]; simp [mul_ite]] at h
  refine h.symm.trans (P.congr ?_)
  intro i
  by_cases hi : Y i = y <;> simp [hi,Law.map,Law.mass,Law.prob,Law.bind,Law.point]

theorem matrix_col (P : Law Ω) (Y X : Ω → Finset V) (x : Finset V) :
    col (matrix P Y X) x = (P.map X).mass x := by
  have h := matrix_sum P Y X (fun _ t => if t = x then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero,Fintype.sum_ite_eq'] at h
  refine h.symm.trans (P.congr ?_)
  intro i
  by_cases hi : X i = x <;> simp [hi,Law.map,Law.mass,Law.prob,Law.bind,Law.point]

theorem matrix_sub (P : Law Ω) (Y X : Ω → Finset V)
    (h : P.E (fun i => lost (Y i) (X i)) = 0) :
    ∀ y x, ¬x ⊆ y → matrix P Y X y x = 0 := by
  rw [matrix_sum P Y X lost] at h
  have hn (y x : Finset V) (_ : x ∈ univ) : 0 ≤ matrix P Y X y x * lost y x :=
    mul_nonneg (Law.mass_nn _ _) (by unfold lost; split <;> norm_num)
  intro y x hs
  have hh := (sum_eq_zero_iff_of_nonneg (fun y _ => sum_nonneg (hn y))).mp h y (mem_univ _)
  simpa [lost,hs] using (sum_eq_zero_iff_of_nonneg (hn y)).mp hh x (mem_univ _)

theorem Cheap.result {V : Type*} [Fintype V] [LinearOrder V] {μ : Law (Finset V)} {P : Law Ω} {Y : Ω → Finset V} {err : ℝ}
    (c : Cheap P Y q err) (hm : ∀ y, (P.map Y).mass y = μ.mass y) (B : Tilt q μ) :
    Nonempty (Coupling μ q err) ∧ B.cost / Real.log 2 ≤ 2*err := by
  let Y' := fun i : Ω × Finset V => Y i.1
  have hr (Z : Law (Ω × Finset V))
      (hz : ∀ F, Z.E (fun i => F i.1) = P.E F) (y) :
      ∑ x, matrix Z Y' Prod.snd y x = μ.mass y := by
    rw [matrix_row,← hm]
    unfold Law.mass Law.prob
    exact hz (fun i => @ite ℝ (Y i = y) (Classical.propDecidable _) 1 0)
  refine ⟨⟨⟨matrix c.Z Y' Prod.snd,fun _ _ => Law.mass_nn _ _,hr c.Z c.Z_fst,
    fun x => (matrix_col _ _ _ _).trans (c.exact_product x),?_⟩⟩,?_⟩
  · rw [← matrix_sum]
    exact c.inclusion_error
  · have hplan : Plan μ (matrix c.X Y' Prod.snd) :=
      ⟨fun _ _ => Law.mass_nn _ _,hr c.X c.X_fst,matrix_sub _ _ _ c.contained⟩
    have hh := B.cost_min hplan
    rw [funext (matrix_col c.X Y' Prod.snd)] at hh
    exact (div_le_div_of_nonneg_right hh (Real.log_nonneg (by norm_num))).trans c.entropy_bits

namespace Tilt
variable (A : Tilt p μ)
abbrev Sample (V : Type*) := (Finset V × Finset V) × Finset V

def sample (ht : 0 < t) (ht1 : t < 1) : Law (Sample V) :=
  (Law.ofMass (fun i : Finset V × Finset V => A.mat i.1 i.2)
    (fun i => A.plan.nn _ _) (by rw [Fintype.sum_prod_type]; simp [A.plan.row,μ.mass_sum])).bind
      fun i => (product V ht ht1).map (fun w => (i,w))

def word (i : Sample V) := i.1.1
def mask (i : Sample V) := (i.1.2 ∩ i.2) ∩ i.1.1

theorem sample_word (ht : 0 < t) (ht1 : t < 1) (y) :
    ((A.sample ht ht1).map word).mass y = μ.mass y := by
  have hh (F : Finset V → ℝ) : (A.sample ht ht1).E (fun i => F (word i)) = μ.E F := by
    change (∑ i : Finset V × Finset V, A.mat i.1 i.2 *
      (product V ht ht1).E (fun _ => F i.1)) = _
    rw [Fintype.sum_prod_type,μ.expand]
    simp only [Law.const,← sum_mul,A.plan.row]
  unfold Law.mass Law.prob
  exact hh (fun x => @ite ℝ (x = y) (Classical.propDecidable _) 1 0)

theorem sample_mask (ht : 0 < t) (ht1 : t < 1) (F : Finset V → ℝ) :
    (A.sample ht ht1).E (fun i => F (mask i)) =
      ∑ x, col A.mat x * thin t x F := by
  change (∑ i : Finset V × Finset V, A.mat i.1 i.2 *
      (∑ w, Frag.ber t w * F ((i.2 ∩ w) ∩ i.1))) = _
  rw [Fintype.sum_prod_type,sum_comm]
  unfold col
  refine sum_congr rfl fun x _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : x ⊆ y
  · have hh (w : Finset V) : (x ∩ w) ∩ y = x ∩ w := inter_eq_left.mpr (inter_subset_left.trans h)
    simp only [hh,thin]
  · simp [A.plan.sub _ _ h]

end Tilt
end Sparse
