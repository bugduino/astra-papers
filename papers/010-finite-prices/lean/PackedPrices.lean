import CubicPrices
namespace Astra.Finite.Packed
noncomputable section
set_option synthInstance.maxSize 4096
open Classical Finset Bank
variable {i o l B C : ℕ}

lemma high (i : ℕ) : 8 ≤ rare i := by
  have := pow_pos (np i) 3
  unfold rare; omega

lemma fixed_high (o : ℕ) : 8 ≤ Fixed.r o := by
  have hu : 8192 ≤ Fixed.units :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 13 ≤ 14986)
  have he := Nat.le_mul_of_pos_left Fixed.units (Nat.two_pow_pos (84*o))
  unfold Fixed.r Fixed.dist; omega

theorem all_prices (cfg : Setup i) (hi : Fits C l i) (ho : Fixed.factor l * Fixed.dist o ≤ l)
    (couple : ∀ x, Pairing cfg l o x)
    {m k : ℕ} {f : Fn (Site l)} {a : Set (Fn (Site l))}
    (c : Shared (Site l) m k a) (out : f ∈ a)
    (good : Everywhere (CNF.flagged l) f) : n i*r i < k := by
  refine global_cost (N:=5*l+1) (r:=r i) (fun B len t hk ht sm => ?_) c out good
  have h := combined couple hi ho len
  haveI := h.live
  obtain ⟨z,hz⟩ := falls (high i) (h.additions t hk ht f sm)
  exact ⟨_,hz⟩

theorem Statement.finite {price : Seeds i o l B → Astra.V (Site l)}
    (law : Statement i o l B price) (hi : Fits C l i) (ho : Fixed.factor l * Fixed.dist o ≤ l)
    (len : 5*l+1 ≤ B) (order : Order (Seeds i o l B))
    {z : ℝ} (hz : z ≤ ((n i^3:ℕ):ℝ)) :
    let val := price ∘ decode law.live order
    (∀ x, Short (5*l+1) B (val x)) ∧
    ∀ t, 1 ≤ t → t ≤ tolerance B →
    (∀ f, Eligible f B (n i*r i) (r i) →
      Rate (fun x => Success (CNF.flagged l) f t (val x)) (Real.exp (-z))) ∧
    (∀ f a b, Rational (Site l) a b f → (a ≤ 10*Fixed.r o ∨ b ≤ 2^Fixed.r o) →
      Rate (fun x => Success (CNF.flagged l) f t (val x)) (Real.exp (-(Fixed.r o/4:ℝ)))) := by
  refine ⟨fun x => short_prices (law.integer _) ?_,?_⟩
  · intro j
    refine le_trans (law.bounded _ j) ?_
    have sa : steps i ≤ 5*l+1 := by have := hi.2.2.1; unfold steps; omega
    have sb : Fixed.d o ≤ 5*l+1 :=
      (Fixed.step_bound _).trans ((Fixed.budget ho).1.trans (by omega))
    rw [cap,depthCap,Fintype.card_fin,pow_succ (2:ℝ) (1024*(5*l+1)^2*B),mul_two]
    exact add_le_add (pow_le_pow_right₀ (by norm_num) (price_width (by omega) len sa))
      (pow_le_pow_right₀ (by norm_num) (price_width (by omega) len sb))
  · intro t h1 h2
    constructor
    · intro f sm
      refine fair_rate law.live order (high i) ?_ (law.additions t h1 h2 f sm)
      unfold rare
      push_cast at hz ⊢
      linarith [show (0:ℝ) ≤ (n i:ℝ)^3 by positivity]
    · intro f a b c sm
      have h := (law.depth t h1 h2 f a b c sm).grow (show (4:ℝ)/2^Fixed.r o ≤ 6/2^Fixed.r o by gcongr; norm_num)
      exact fair_rate (a:=(Fixed.r o:ℝ)/4) law.live order (fixed_high o) (by linarith) h
#print axioms Statement.finite
#print axioms all_prices
end
end Astra.Finite.Packed
