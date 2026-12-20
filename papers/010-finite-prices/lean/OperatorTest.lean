import Trace10
namespace Astra.Moment
noncomputable section
open Classical Finset Real
open scoped RealInnerProductSpace
variable {E J L : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype J]
    [Fintype L] [Nonempty L] {p d : ℕ}

lemma choose_control (p d : ℕ) (large : 1024*p ≤ d) :
    (16:ℝ)^p * (((d.choose p * p^(2*p) : ℕ):ℝ)*2^(2*p)) ≤ ((d:ℝ)/2)^(2*p) := by
  have he : (d.choose p:ℝ) * (p:ℝ)^p ≤ (4*(d:ℝ))^p := by exact_mod_cast cheap_choose d p
  have hc : 1024*(p:ℝ) ≤ d := by exact_mod_cast large
  push_cast
  calc
    _ = (d.choose p:ℝ)*p^p * ((16:ℝ)*p*4)^p := by rw [two_mul,pow_add,pow_add]; rw [mul_pow,mul_pow,show (4:ℝ) = 2^2 by norm_num,← pow_mul,two_mul,pow_add]; ring
    _ ≤ (4*(d:ℝ))^p * (16*(p:ℝ)*4)^p := mul_le_mul_of_nonneg_right he (by positivity)
    _ ≤ _ := by
      rw [← mul_pow,pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg d)]) _

def fails (Y : L → Op E) (x : Fin d → L) :=
  ∃ v : E, ‖v‖ = 1 ∧ (d:ℝ)/2 ≤ ⟪(∑ i, Y (x i)) v,v⟫

lemma sym_sum (Y : L → Op E) (s : ∀ l, Sym (Y l)) (x : Fin d → L) :
    Sym (∑ i, Y (x i)) := by
  intro v w
  simp only [ContinuousLinearMap.sum_apply,sum_inner,inner_sum,s _ _ _]

theorem matrix_rate [Nontrivial E] (Y : L → Op E) (s : ∀ l, Sym (Y l))
    (cen : ∑ l, Y l = 0) (small : ∀ l, ‖Y l‖ ≤ 2)
    (b : OrthonormalBasis J ℝ E) (large : 1024*p ≤ d) {j : ℕ} (hj : p = 2^j) :
    16^p * (univ.filter (fails (d:=d) Y)).card ≤ Fintype.card J * Fintype.card (Fin d → L) := by
  let C := (univ : Finset (Fin d → L)).filter (fails Y)
  let f (x : Fin d → L) := tr b ((∑ i, Y (x i))^(2*p))
  have hi (x : Fin d → L) (hx : x ∈ C) : ((d:ℝ)/2)^(2*p) ≤ f x := by
    obtain ⟨v,hv,e⟩ := (mem_filter.mp hx).2
    exact trace_lower (sym_sum Y s x) v hv (by positivity) e hj b
  have nn (x : Fin d → L) : 0 ≤ f x := by
    unfold f
    rw [even (sym_sum Y s x)]
    exact sum_nonneg fun _ _ => sq_nonneg _
  have sub := (sum_le_sum hi).trans (sum_le_sum_of_subset_of_nonneg (subset_univ C)
    (fun x _ _ => nn x))
  rw [sum_const,nsmul_eq_mul] at sub
  have up := moment Y cen small (tr b) _ (by positivity) (tr_cost b)
    (by rw [Fintype.card_fin]; omega : p ≤ Fintype.card (Fin d))
  rw [Fintype.card_fin] at up
  have hp : 0 < p := by rw [hj]; positivity
  have hd : 0 < d := by omega
  suffices hh : (16:ℝ)^p * C.card ≤ (Fintype.card J:ℝ) * Fintype.card (Fin d → L) by
    exact_mod_cast hh
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < ((d:ℝ)/2)^(2*p) by positivity)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (sub.trans up) (by positivity : (0:ℝ) ≤ 16^p)).trans ?_
  convert mul_le_mul_of_nonneg_left (choose_control p d large)
    (by positivity : (0:ℝ) ≤ Fintype.card J * (Fintype.card (Fin d → L):ℝ)) using 1
  ring
#print axioms matrix_rate
end
end Astra.Moment
