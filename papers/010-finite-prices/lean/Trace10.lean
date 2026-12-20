import RareWords
import Radial
namespace Astra.Moment
noncomputable section
open Classical Finset Real
open scoped RealInnerProductSpace
variable {E J : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype J]
variable {p : ℕ}

abbrev Op (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := E →L[ℝ] E
def Sym (T : Op E) := ∀ x y, ⟪T x,y⟫ = ⟪x,T y⟫
def tr (b : OrthonormalBasis J ℝ E) : Op E →ₗ[ℝ] ℝ where
  toFun T := ∑ i, ⟪T (b i), b i⟫
  map_add' T U := by simp [inner_add_left,sum_add_distrib]
  map_smul' c T := by simp [real_inner_smul_left,mul_sum]
lemma Sym.power {T : Op E} (s : Sym T) (n : ℕ) : Sym (T^n) := by
  induction n with
  | zero => intro x y; simp
  | succ n ih =>
    intro x y
    conv_lhs => rw [pow_succ',ContinuousLinearMap.mul_apply,s,ih]
    conv_rhs => rw [pow_succ,ContinuousLinearMap.mul_apply]
lemma tr_cost (b : OrthonormalBasis J ℝ E) (T : Op E) :
    tr b T ≤ Fintype.card J * ‖T‖ := by
  have he (i) (_ : i ∈ (univ : Finset J)) : ⟪T (b i),b i⟫ ≤ ‖T‖ := by
    refine le_trans (real_inner_le_norm _ _) ?_
    simpa [b.norm_eq_one] using T.le_opNorm (b i)
  simpa [tr] using sum_le_sum he
lemma squares (b : OrthonormalBasis J ℝ E) (v : E) :
    ∑ i, ⟪b i,v⟫^2 = ‖v‖^2 := by
  have h := congrArg (fun z => ⟪z,v⟫) (b.sum_repr v)
  simpa only [sum_inner,real_inner_smul_left,OrthonormalBasis.repr_apply_apply,← pow_two,
    real_inner_self_eq_norm_sq] using h
lemma square {T : Op E} (s : Sym T) (v : E) (n : ℕ) :
    ⟪(T^(2*n)) v,v⟫ = ‖(T^n) v‖^2 := by
  rw [two_mul,pow_add,ContinuousLinearMap.mul_apply,s.power n,real_inner_self_eq_norm_sq]
lemma even {T : Op E} (s : Sym T) (n : ℕ) (b : OrthonormalBasis J ℝ E) :
    tr b (T^(2*n)) = ∑ i, ‖(T^n) (b i)‖^2 := by
  simp only [tr,LinearMap.coe_mk,AddHom.coe_mk,square s]
lemma sumbound {T : Op E} (s : Sym T) (v : E) (hv : ‖v‖ = 1)
    (b : OrthonormalBasis J ℝ E) : ‖T v‖^2 ≤ ∑ i, ‖T (b i)‖^2 := by
  rw [← squares b]
  refine sum_le_sum fun i _ => ?_
  rw [← s]
  have h := abs_real_inner_le_norm (T (b i)) v
  rw [hv,mul_one] at h
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
lemma amplify {T : Op E} (s : Sym T) (v : E) (hv : ‖v‖ = 1)
    {r : ℝ} (hr : 0 ≤ r) (big : r ≤ ⟪T v,v⟫) (j : ℕ) :
    r^(2^j) ≤ ‖(T^(2^j)) v‖ := by
  induction j with
  | zero => simpa [hv] using big.trans (real_inner_le_norm _ _)
  | succ j ih =>
    rw [pow_succ']
    refine le_trans ?_ (show ⟪(T^(2*2^j)) v,v⟫ ≤ ‖(T^(2*2^j)) v‖ by
      simpa [hv] using real_inner_le_norm ((T^(2*2^j)) v) v)
    rw [square s,mul_comm (2:ℕ),pow_mul]
    exact pow_le_pow_left₀ (by positivity) ih 2
lemma trace_lower {T : Op E} (s : Sym T) (v : E) (hv : ‖v‖ = 1)
    {r : ℝ} (hr : 0 ≤ r) (big : r ≤ ⟪T v,v⟫) {j : ℕ} (hj : p = 2^j)
    (b : OrthonormalBasis J ℝ E) : r^(2*p) ≤ tr b (T^(2*p)) := by
  subst p
  rw [even s,mul_comm (2:ℕ),pow_mul]
  exact (pow_le_pow_left₀ (by positivity) (amplify s v hv hr big j) 2).trans
    (sumbound (s.power _) v hv b)
end
end Astra.Moment
