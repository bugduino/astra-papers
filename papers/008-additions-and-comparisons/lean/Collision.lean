import FiniteBounds
import Mathlib.Data.Nat.Choose.Bounds
namespace Astra
noncomputable section
open Classical Finset Real

lemma cheap_choose (n k : ℕ) :
    n.choose k * k^k ≤ (4*n)^k := by
  have hex : exp 1 ≤ 4 := by
    have hh := add_one_le_exp (-(1/2))
    rw [exp_neg,le_inv_comm₀ (by norm_num) (exp_pos _)] at hh
    have he : exp (1/2) ≤ 2 := hh.trans (by norm_num)
    rw [show (1:ℝ) = 1/2+1/2 by norm_num,exp_add]
    nlinarith [exp_pos (1/2)]
  have he : exp (k:ℝ) ≤ (4:ℝ)^k := by
    rw [← mul_one (k:ℝ),exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le hex _
  have hx : (n.choose k : ℝ) * (k:ℝ)^k ≤ (4*(n:ℝ))^k := by
    calc
      _ ≤ ((n:ℝ)^k / k.factorial) * (k:ℝ)^k :=
        mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div _ _) (by positivity)
      _ = ((k:ℝ)^k / k.factorial) * (n:ℝ)^k := by ring
      _ ≤ 4^k * (n:ℝ)^k := mul_le_mul_of_nonneg_right
        ((pow_div_factorial_le_exp _ (by positivity) _).trans he) (by positivity)
      _ = _ := (mul_pow _ _ _).symm
  exact_mod_cast hx

lemma collision_pair {s b j : ℕ} (hj : 2*j ≤ s) (hb : s ≤ b) :
    (b.choose j)^2 * (j^2)^s ≤ (4*b)^s * s^s := by
  let r := s-2*j
  have hr : r + 2*j = s := by unfold r; omega
  calc
    _ = (b.choose j * j^j)^2 * j^r * j^s := by
      rw [mul_pow,← pow_mul,← pow_mul, mul_assoc ((b.choose j)^2),
        ← pow_add,mul_assoc ((b.choose j)^2),← pow_add]
      rw [show j*2+r+s = 2*s by omega]
    _ ≤ ((4*b)^j)^2 * (4*b)^r * s^s := by
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (cheap_choose _ _) _)
        (Nat.pow_le_pow_left (by omega) _)) (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by rw [← pow_mul,← pow_add,show j*2+r = s by omega]

lemma collision_small {n b s j : ℕ} (hp : 0 < s) (hj : 2*j ≤ s) (hb : s ≤ b)
    (hs : 256 * n * s ≤ b^2) :
    (4^s * (n.choose s * (b.choose j)^4)) * (j^4)^s ≤ (b^4)^s := by
  apply le_of_mul_le_mul_right _ (pow_pos hp s)
  calc
    _ = 4^s * (n.choose s * s^s) * ((b.choose j)^2 * (j^2)^s)^2 := by
      simp only [mul_pow,← pow_mul]
      ring
    _ ≤ 4^s * (4*n)^s * ((4*b)^s * s^s)^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (cheap_choose _ _))
        (Nat.pow_le_pow_left (collision_pair hj hb) _)
    _ = (256*n*s*b^2)^s * s^s := by
      rw [← mul_pow,← mul_pow,pow_right_comm,← mul_pow]
      ring_nf
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
      ((Nat.mul_le_mul_right (b^2) hs).trans (by nlinarith [show b^2*b^2 = b^4 by ring])) _)

variable {I X : Type} [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X]

def allIn (S : Finset I) (T : Finset X) : Finset (I → X) :=
  univ.filter fun x => ∀ i ∈ S, x i ∈ T

lemma box_count (S : Finset I) (T : Finset X) :
    (allIn S T).card * Fintype.card X ^ S.card ≤ T.card ^ S.card * Fintype.card (I → X) := by
  let f : (allIn S T) × (S → X) → (S → T) × (I → X) :=
    fun p => (fun i => ⟨p.1.val i.val,(mem_filter.mp p.1.property).2 i.val i.property⟩,
      fun i => if h : i ∈ S then p.2 ⟨i,h⟩ else p.1.val i)
  have hi : Function.Injective f := by
    rintro ⟨x,a⟩ ⟨y,b⟩ he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    apply Prod.ext
    · apply Subtype.ext
      funext i
      by_cases h : i ∈ S
      · exact congrArg Subtype.val (congrFun h1 ⟨i,h⟩)
      · simpa [f,h] using congrFun h2 i
    · funext i
      simpa [f,i.property] using congrFun h2 i.val
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe] using
    Fintype.card_le_of_injective f hi

#print axioms collision_small
#print axioms box_count
end
end Astra
