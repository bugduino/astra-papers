import FragMixed
import FragMask

/-! Explicit threshold statements in the logarithmic scales of the paper. -/
noncomputable section
namespace Frag
open Finset Real
open scoped Classical
variable {V X : Type*} [Fintype V] [DecidableEq V] [Fintype X]
  {μ : X → ℝ} {row : X → Finset V} {q R ε : ℝ} {j : ℕ}

lemma log_rounds {j : ℕ} (hj : 0 < j) : 1 ≤ logb 2 (2*(j:ℝ)) := by
  refine le_trans ?_ (rounds_logb hj)
  unfold rounds; simp

theorem maskspread_exp (h : Cap R μ row) (hm : ∑ i, μ i = 1)
    (hj : ∀ x, 0 < μ x → (row x).card ≤ j)
    (hj' : 0 < j) (hR : 0 < R) (hq : 0 < q) (hq1 : q ≤ 1)
    (hbudget : 2^27*logb 2 (2*(j:ℝ)) ≤ q*R) :
    fail q (fun U => Supports (q*R/(2^25*logb 2 (2*(j:ℝ))))
      (InsideSupport row μ U)) ≤ exp (-(q*R/(2^27*logb 2 (2*(j:ℝ))))/3) := by
  let L := logb 2 (2*(j:ℝ))
  have hl : 0 < L := lt_of_lt_of_le zero_lt_one (log_rounds hj')
  let p := 2^24*L/R
  let x := q*R/(2^26*L)
  have hp : (rounds j:ℝ)*2^24 ≤ p*R := by
    unfold p L
    rw [div_mul_cancel₀ _ hR.ne']
    linarith [rounds_logb hj']
  have hx : 2 ≤ x := (le_div_iff₀ (by positivity)).mpr (by unfold L; linarith)
  have ht := Nat.lt_floor_add_one x
  have ht' : 0 < ⌊x⌋₊ := by exact_mod_cast (show (0:ℝ) < ⌊x⌋₊ by linarith)
  have hv : (↑(4*⌊x⌋₊ : ℕ) : ℝ)*p ≤ q := by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    have hh := Nat.floor_le (show 0 ≤ x by linarith)
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 4)) (by unfold p; positivity)).trans ?_
    unfold x p
    exact le_of_eq (by field_simp; ring)
  have hh := maskspread h hm hj hR hp ht' hv hq1
  have he : q/(2*p) = q*R/(2^25*L) := by unfold p; field_simp; ring
  rw [he] at hh
  refine hh.trans ?_
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_pow,log_exp]
  have hlog : log (2/3) ≤ -(1/3) := by
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2/3)]
  have he' : q*R/(2^27*L) = x/2 := by unfold x; ring
  change _ ≤ -(q*R/(2^27*L))/3
  rw [he']
  linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α:=ℝ) ⌊x⌋₊)]

namespace Mixed

theorem threshold (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V X : Type} [Fintype V] [DecidableEq V] [Fintype X]
      {K : ℕ} {r s q : ℝ} {μ : X → ℝ} {F : X → Parts V},
      Family r s K μ F → (∑ i, μ i = 1) → 0 < K → 0 < q → q ≤ 1 →
      C ≤ q^2*r/(K*(logb 2 (2*(K:ℝ)))^2) →
      C ≤ q*s/logb 2 (2*(K:ℝ)) → fail q (Hits F μ) ≤ ε := by
  let u := min (1/2) (ε/2)
  have hu : 0 < u := lt_min (by norm_num) (by positivity)
  have hu' : u ≤ 1/2 := min_le_left _ _
  have hu'' : u ≤ ε/2 := min_le_right _ _
  refine ⟨1000/u,by positivity,?_⟩
  intro V X _ _ _ K r s q μ F h hm hk hq hq1 hpair hsingle
  let L := logb 2 (2*(K:ℝ))
  have hl : 1 ≤ L := log_rounds hk
  have hl' : 0 < L := by linarith
  have hp : 0 < q/L := by positivity
  have hp' : q/L ≤ 1 := (div_le_one hl').mpr (hq1.trans hl)
  have hb : (rounds K:ℝ)*(q/L) ≤ q :=
    (mul_le_mul_of_nonneg_right (rounds_logb hk) hp.le).trans_eq (mul_div_cancel₀ _ hl'.ne')
  have hpr : 1000*K ≤ u*(q/L)^2*r := by
    change 1000/u ≤ q^2*r/(K*L^2) at hpair
    rw [div_le_div_iff₀ hu (by positivity)] at hpair
    rw [div_pow,← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith
  have hps : 1000 ≤ u*(q/L)*s := by
    change 1000/u ≤ q*s/L at hsingle
    rw [div_le_div_iff₀ hu hl'] at hsingle
    rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ hl']
    linarith
  have hr : 0 < r := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hpr) (by positivity)
  have hs : 0 < s := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hps) (by positivity)
  refine (mixedhit h hm ⟨hk,hr,hs,hp,hp',hu,by linarith,hpr,hps⟩ hb hq1).trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith

end Mixed
end Frag
