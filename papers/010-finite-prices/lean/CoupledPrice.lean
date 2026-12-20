import CoupledScore
namespace Astra.Finite.Coupled
noncomputable section
open Classical Finset
variable {I P J D U O Q E : Type} [Fintype I] [Fintype P]
  [Fintype J] [Fintype D] [Fintype U] [Fintype O] [Fintype Q] [Fintype E]
  {H M T d e : ℕ} {F : Finset (V J)}
  {A : Data I P D H} {B : Data O Q E M} (c : Coupled A B F U)

lemma whole (a : Sample I D T d) (b : Sample O E T e) : Integral (c.prices a b) :=
  ((Integral.lock c.aux (fun x => c.bits x (B.report b.1.2)) (mass J D E H M T d e)
    (A.report a.1.2)).add (raw_integral _ _ _)).add (raw_integral _ _ _)

lemma cap {p : ℕ} (a : Sample I D (grid p) d) (b : Sample O E (grid p) e)
    (ra : Fintype.card D ≤ 2*Fintype.card J) (rb : Fintype.card E ≤ 2*Fintype.card J)
    (ha : H ≤ (2^Fintype.card J)^402) (hm : M ≤ (2^Fintype.card J)^402)
    (i : J) : |c.prices a b i| ≤
      (2:ℝ)^digits (Fintype.card J) d p + 2^digits (Fintype.card J) e p := by
  have hc : |c.charge a b i| ≤ mass J D E H M (grid p) d e := by
    by_cases mem : ∃ t, c.aux t = i
    · obtain ⟨t,rfl⟩ := mem
      simp [charge,lockPrice,extend,c.aux.injective.eq_iff,signs]
      split <;> simp
    · push_neg at mem
      simp [charge,lockPrice,extend,mem]
  have aa := width_bound J D (d:=d) (B:=p) ra ha
  have bb := width_bound J E (d:=e) (B:=p) rb hm
  have he := c.near (grid_pos _) a b i
  have h := abs_sub_le (c.prices a b i) (c.charge a b i) 0
  simp only [sub_zero] at h
  refine (h.trans (add_le_add he hc)).trans ?_
  · unfold mass
    push_cast
    have ax : (lockSize J D H (grid p) d:ℝ) + rad (Fintype.card D) H (grid p) d ≤
        (2:ℝ)^digits (Fintype.card J) d p := by exact_mod_cast aa
    have bx : (lockSize J E M (grid p) e:ℝ) + rad (Fintype.card E) M (grid p) e ≤
        (2:ℝ)^digits (Fintype.card J) e p := by exact_mod_cast bb
    linarith

variable {p r budget h g ell R : ℕ} {K : ℝ} {f : Fn J}
lemma shared [Nonempty I] (hb : Binary F)
    (b : Sample O E (grid (depthCap J budget)) e)
    (par : Limits (Fintype.card I) (Fintype.card P) h ell R g d r p)
    (far : Apart (nullspace A.rows) h)
    (rob : Robust (nullspace A.rows) g ell R h)
    (len : Fintype.card J ≤ budget) (hk : 1 ≤ K) (hK : K ≤ tolerance budget)
    (sm : Eligible f budget (ell*p) p) :
    Rate (fun a : Sample I D (grid (depthCap J budget)) d => Success F f K (c.prices a b)) (4/2^r) := by
  have st : d ≤ depthCap J budget := by
    have := par.space
    have := Fintype.card_le_of_injective c.left c.left.injective
    have := expanded J budget
    omega
  have t := c.sliced hb b far par.size st
  simp only [←at_slice]
  exact t.eligible rob par report_size len hk hK sm

lemma depth [Nonempty O] (hb : Binary F)
    (a : Sample I D (grid (depthCap J budget)) d)
    (far : Apart (nullspace B.rows) h) (size : h ≤ Fintype.card O)
    (hd : e ≤ Fintype.card O) (hr : 10*r ≤ Fintype.card O)
    (tail : 2*Fintype.card O*(r + 3*(10*r)) ≤ e*h)
    (room : Fintype.card Q+e+r ≤ Fintype.card O)
    (len : Fintype.card J ≤ budget) (hk : 1 ≤ K) (hK : K ≤ tolerance budget)
    {n l : ℕ} (cf : Rational J n l f) (sm : n ≤ 10*r ∨ l ≤ 2^r) :
    Rate (fun b : Sample O E (grid (depthCap J budget)) e => Success F f K (c.prices a b)) (4/2^r) := by
  have le := (Fintype.card_le_of_injective c.right c.right.injective).trans len
  have bd := expanded J budget
  have t := c.swap.sliced hb a far size (hd.trans (le.trans bd))
  have kk := hK.trans (show tolerance budget ≤ tolerance (depthCap J budget) from
    pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by decide) bd))
  have result := t.shallow (by omega : r ≤ depthCap J budget)
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (hr.trans le) _))
    tail report_size.le room hk kk cf sm
  simp only [at_slice,c.symmetry] at result
  exact result
#print axioms shared
#print axioms depth
end
end Astra.Finite.Coupled
