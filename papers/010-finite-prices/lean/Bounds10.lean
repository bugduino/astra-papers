import DoubleAll
import Fair
import Mathlib.Data.Complex.ExponentialBounds
namespace Astra.Finite
noncomputable section
open Classical Finset
variable {X J : Type} [Fintype X] [Fintype J] {d N B r : ℕ}

lemma price_width (hn : 1 ≤ N) (hb : N ≤ B) (pd : d ≤ N) :
    digits N d ((B+2)*(2*N+1)) ≤ 1024*N^2*B := by
  let p := (B+2)*(2*N+1)
  have hp : p ≤ 9 * B * N := by
    have := Nat.mul_le_mul (show B+2 ≤ 3*B by omega) (show 2*N+1 ≤ 3*N by omega)
    unfold p; nlinarith
  let v := 8*(p+1)
  have pos : 1 ≤ B*N := Nat.mul_pos (by omega) hn
  have lt : 3+v ≤ 150*(B*N) := by unfold v; rw [mul_assoc] at hp; omega
  have le : 1 ≤ B := by omega
  have pn : N ≤ B*N := Nat.le_mul_of_pos_left _ le
  have pn' : B*N ≤ B*N*N := Nat.le_mul_of_pos_right _ hn
  have hd := Nat.mul_le_mul (show 2+v ≤ 150*(B*N) by omega) pd
  change (2+v)*d+(3+v)+v+405*N+4 ≤ _
  nlinarith

def Short (N B : ℕ) (p : V J) :=
  ∀ j, ∃ z : ℤ, p j = z ∧ z.natAbs ≤ 2^(1024*N^2*B+1)

lemma short_prices {p : V J} (hp : Integral p)
    (bound : ∀ i, |p i| ≤ (2:ℝ)^(1024*N^2*B+1)) : Short N B p := by
  intro i
  obtain ⟨z,hz⟩ := hp i
  have h := bound i
  rw [hz,←Int.cast_abs,← Int.natCast_natAbs] at h
  exact ⟨z,hz,by exact_mod_cast h⟩

lemma tail_exp {a : ℝ} (hr : 8 ≤ r) (ha : 4*a ≤ r) :
    2*(6/(2:ℝ)^r) ≤ Real.exp (-a) := by
  have hp : 8 ≤ (r:ℝ) := by exact_mod_cast hr
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  have he : (2:ℝ)^r = Real.exp (r*Real.log 2) := by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
  rw [he,←Real.exp_add]
  refine le_trans (b:=(2:ℝ)^4) (by norm_num) ?_
  rw [← Real.exp_log (by positivity : 0 < (2:ℝ)^4),Real.log_pow,Real.exp_le_exp]
  norm_num
  nlinarith [Real.log_two_gt_d9]

lemma falls {P : X → Prop} [Nonempty X] (hr : 8 ≤ r)
    (h : Rate P (6/2^r)) : ∃ z, ¬P z := by
  by_contra! h'
  unfold Rate ntrue at h
  simp only [if_pos (h' _),sum_const,card_univ,nsmul_eq_mul] at h
  have b := le_of_mul_le_mul_left h (show (0:ℝ) < Fintype.card X by
    exact_mod_cast Fintype.card_pos)
  rw [le_div_iff₀ (by positivity)] at b
  linarith [pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hr]

def Everywhere (F : Finset (V J)) (f : Fn J) :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ x : V J, (∀ i, 0 < x i) →
    partition F x / K ≤ f x ∧ f x ≤ K * partition F x

lemma wide_tolerance (K : ℝ) : ∃ n : ℕ, ∀ B ≥ n, K ≤ tolerance B := by
  obtain ⟨n,hn⟩ := exists_nat_gt K
  refine ⟨n,fun B hb => ?_⟩
  have h : (n:ℝ) ≤ (2^B:ℕ) := by
    exact_mod_cast hb.trans (Nat.lt_two_pow_self.le)
  unfold tolerance
  linarith [power (2^B)]

lemma global_cost {F : Finset (V J)} {k a n : ℕ} {f : Fn J} {A : Set (Fn J)}
    (arg : ∀ B ≥ N, ∀ K, 1 ≤ K → K ≤ tolerance B →
      Eligible f B a r → ∃ x, ¬Success F f K x)
    (c : Shared J n k A) (out : f ∈ A) (good : Everywhere F f) : a < k := by
  obtain ⟨K,hk,h⟩ := good
  obtain ⟨u,hu⟩ := wide_tolerance K
  let B := max u (max n N)
  by_contra! hsmall
  obtain ⟨x,hx⟩ := arg B (by unfold B; omega) K hk (hu B (by unfold B; omega))
    (.inl ⟨n,k,A,c,out,by unfold B; omega,hsmall⟩)
  exact hx (h _ (prices_pos _))
end
end Astra.Finite
