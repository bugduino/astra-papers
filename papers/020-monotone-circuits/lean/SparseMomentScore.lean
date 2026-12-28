import SparseMomentBase
/-! An entropy estimate for squared conditional means. -/
noncomputable section
namespace Sparse
open Finset
open Real (log)
variable {V : Type*} [Fintype V] [LinearOrder V] {p M C : ℝ} (P : Law (Finset V))

omit [LinearOrder V] in
theorem log_test (hC : 1 ≤ C) (hcap : ∀ x, P.mass x ≤ C * Frag.ber p x)
    (F : Finset V → ℝ) (hf : ∀ x, 0 < F x)
    (h : (∑ x, Frag.ber p x * F x) ≤ 1) :
    P.E (fun x => log (F x)) ≤ log C := by
  have hc : 0 < C := by linarith
  have he : P.E F ≤ C := by
    rw [P.expand]
    refine le_trans (sum_le_sum (s:=univ) (fun i _ =>
      mul_le_mul_of_nonneg_right (hcap i) (hf i).le)) ?_
    simp only [mul_assoc,← mul_sum]
    exact mul_le_of_le_one_right hc.le h
  have hh (i) : log (F i) - log C ≤ C⁻¹ * F i - 1 := by
    rw [← Real.log_div (hf i).ne' hc.ne',mul_comm,← div_eq_mul_inv]
    exact Real.log_le_sub_one_of_pos (div_pos (hf i) hc)
  have hk := P.mono hh
  rw [P.sub,P.sub,P.const,P.const,P.mul] at hk
  linarith [show C⁻¹ * P.E F ≤ 1 from (inv_mul_le_iff₀ hc).mpr (by simpa)]

def stake (p M : ℝ) (i : V) := advantage P p i / (4*M)

def increment (p M : ℝ) (i : V) (x : Finset V) :=
  stake P p M i * direction P p i x * bit p i x

theorem stake_range (hp : 0 < p) (h1 : p < 1) (hm : 0 < M) (i : V)
    (h : P.E (fun x => |bit p i x|) ≤ M) :
    0 ≤ stake P p M i ∧ stake P p M i ≤ 1/4 :=
  ⟨div_nonneg (adv_nn P p i) (by positivity),
    (div_le_iff₀ (by positivity : 0 < 4*M)).mpr (by linarith [adv_le P hp h1 i])⟩

theorem inc_bound (hp : 0 < p) (h1 : p < 1) (hm : 0 < M) (i : V)
    (h : P.E (fun x => |bit p i x|) ≤ M) (x) : |increment P p M i x| ≤ 1/2 := by
  have hs := stake_range P hp h1 hm i h
  rw [increment,abs_mul,abs_mul,direction_abs,mul_one,abs_of_nonneg hs.1]
  exact (mul_le_of_le_one_right hs.1 (bit_abs hp h1 i x)).trans (by linarith [hs.2])

theorem gain (hp : 0 < p) (h1 : p < 1) (hm : 0 < M) (i : V)
    (h : P.E (fun x => |bit p i x|) ≤ M) :
    advantage P p i ^ 2 / (8*M) ≤ P.E (fun x => log (1+increment P p M i x)) := by
  have hi : P.E (increment P p M i) = stake P p M i * advantage P p i := by
    rw [← adv_eq P hp h1 i,← P.mul]
    exact P.congr fun x => mul_assoc _ _ _
  have hs : P.E (fun x => increment P p M i x ^ 2) ≤ stake P p M i ^ 2 * M := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (sq_nonneg _))
    rw [← P.mul]
    apply P.mono
    intro x
    rw [← sq_abs,increment,abs_mul,abs_mul,direction_abs,mul_one,mul_pow,sq_abs]
    exact mul_le_mul_of_nonneg_left (sq_le (abs_nonneg _) (bit_abs hp h1 i x)) (sq_nonneg _)
  have hh := P.mono (fun x => small_log (inc_bound P hp h1 hm i h x))
  rw [P.sub,P.mul,hi] at hh
  apply le_trans _ hh
  calc
    _ = stake P p M i * advantage P p i - 2 * (stake P p M i ^ 2 * M) := by
      unfold stake
      field_simp
      ring
    _ ≤ _ := by linarith

theorem adv_sum (hp : 0 < p) (h1 : p < 1) (hm : 0 < M)
    (h : ∀ i, P.E (fun x => |bit p i x|) ≤ M)
    (hC : 1 ≤ C) (hcap : ∀ x, P.mass x ≤ C * Frag.ber p x) :
    (∑ i, advantage P p i ^ 2) ≤ 8*M*log C := by
  let c (i : V) (x : Finset V) := stake P p M i * direction P p i x
  have hc (i j : V) (hj : j ≤ i) (x : Finset V) : c j (x ∪ {i}) = c j x := by
    have hh : pre j (x ∪ {i}) = pre j x := by
      ext k
      by_cases hk : k = i <;> simp [pre,hk,not_lt.mpr hj]
    simp only [c,direction,predBit,hh]
  let F (x : Finset V) := ∏ i, (1+increment P p M i x)
  have hf (x i) : 0 < 1+increment P p M i x := by
    linarith [(abs_le.mp (inc_bound P hp h1 hm i (h i) x)).1]
  have hh := log_test P hC hcap F (fun x => prod_pos fun i _ => hf x i)
    (predictable_prod hp c hc univ).le
  have he (x) : log (F x) = ∑ i, log (1+increment P p M i x) :=
    Real.log_prod univ (fun i => 1+increment P p M i x) (fun i _ => (hf x i).ne')
  simp_rw [he] at hh
  rw [P.sum] at hh
  have hd := (sum_le_sum (s:=univ) (fun i _ => gain P hp h1 hm i (h i))).trans hh
  simp only [div_eq_mul_inv,← sum_mul] at hd
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity : 0 < 8*M),mul_comm] at hd
  exact hd

end Sparse
