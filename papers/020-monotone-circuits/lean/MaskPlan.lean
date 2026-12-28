import MaskLayer
import MaskEnd

/-! Composition and stopping time of the mask schedule. -/
noncomputable section
namespace Comparison.Lifting
open Depth Frag Real Filter
open scoped Classical
variable {x y r v t R ρ ε G d η : ℝ} {N j K l L : ℕ}
    {V B : Type} [Fintype V] [DecidableEq V] [Fintype B] [Nonempty B]

structure Room (V B : Type) [Fintype V] [DecidableEq V] [Fintype B] (N : ℕ)
    (x y ρ ε : ℝ) extends Space N x ε where
  hy : 32 ≤ y
  hyx : y ≤ x
  hrho : x⁻¹ ≤ ρ
  hn' : Fintype.card V ≤ N
  hb' : (Fintype.card B:ℝ) ≤ x
  thin : ∀ p : ℝ, 0 ≤ p → p ≤ y⁻¹ → ∀ L : ℕ, y ≤ L →
    ∀ c : ℝ, 0 < c → log c ≤ L*y⁻¹ →
      ∃ u k a, WeakTest V B u k a p ε ∧ ThinCost B u k L ρ c y⁻¹ ε a

theorem Room.run (s : Room V B N x y ρ ε) (hR : x^192 ≤ R)
    (h : Layer x y r v t j) (hl : (l:ℝ) ≤ x^(71*(j+1)))
    (f : Portion x l L) (hd : Affordable d η N L) :
    ∃ i n, i ≤ j+1 ∧ n ≤ (j+1)*L ∧
      Cascade V B N R ρ (x^144)⁻¹ (2*((N:ℝ)+1)) ε h.cut l L d η i n := by
  induction j using Nat.strong_induction_on generalizing l L r v t d η with
  | h j ih =>
    have hx := s.hx
    have hy := s.hy
    have hp : 0 < x := by linarith
    have loss := s.loss f h.tmin hd
    have cost := s.cost f h.tmin
    obtain ⟨hb,hb'⟩ := s.density f h.tmin
    by_cases hstop : (L:ℝ) ≤ x^104
    · exact ⟨1,L,by omega,Nat.le_mul_of_pos_left L (Nat.succ_pos _),
        .last loss (s.last f hstop h.enough s.hrho hR s.hn' s.hb' hb cost hb')⟩
    have hL : (L:ℝ) ≤ x^(71*j) := by
      rw [mul_add,mul_one,pow_add] at hl
      exact le_of_mul_le_mul_right ((f.less hx).trans hl) (by positivity)
    have hj : 0 < j := by
      by_contra! hzero
      rw [show j = 0 by omega,mul_zero,pow_zero] at hL
      exact hstop (hL.trans (one_le_pow₀ (by linarith)))
    have hh := Nat.sub_add_cancel hj
    have hv : 0 < v*y⁻¹ := mul_pos h.cut.vpos (inv_pos.mpr (by linarith))
    have hv1 : v*y⁻¹ ≤ 1 := mul_le_one₀ h.cut.v1 (by
      have hy0 : 0 < y := by linarith
      positivity) (inv_le_one_of_one_le₀ (by linarith))
    obtain ⟨v',t',h'⟩ := layer (j:=j-1) hx hy s.hyx hv hv1 (by rw [hh]; exact h.next)
    have hlong : x^96 ≤ L := (pow_le_pow_right₀ (by linarith : 1 ≤ x)
      (by decide : 96 ≤ 104)).trans (le_of_not_ge hstop)
    have f' := portion hx hlong
    obtain ⟨i,n,hi,hn,tail⟩ := ih _ (Nat.sub_lt hj (by decide : 0 < 1)) h'
      (by rw [hh]; exact hL) f' (s.next f' hb hb')
    have he := s.hε
    obtain ⟨u,k,a,hw,hc⟩ := s.thin _ h'.nn h'.test L
      (by linarith [s.hyx,f.room hx]) _ (div_pos hb he) (cost.trans (by
        rw [← div_eq_mul_inv]; exact div_le_div_of_nonneg_left (by positivity) (by linarith) s.hyx))
    rw [hh] at hi hn
    refine ⟨i+1,L+n,by omega,?_,.grow loss rfl hc hw tail⟩
    have hle : len L x ≤ L := by
      exact_mod_cast (show (len L x:ℝ) ≤ L from le_trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith : 1 ≤ x))) (f'.less hx))
    rw [Nat.add_mul,one_mul,add_comm]
    exact Nat.add_le_add_right (hn.trans (Nat.mul_le_mul_left j hle)) _

theorem Room.plan (s : Room V B N x y ρ ε) (hR : x^192 ≤ R) (hK : 0 < K)
    (hk : y^(3*K) ≤ x^3) (he : 4*(K:ℝ)*ε ≤ 1/2)
    (hs : ∀ p : ℝ, 0 ≤ p → p ≤ y⁻¹ → ∀ T : Finset V, ∀ P : Law (V → B),
      Pattern G P T → fail p (Post N ρ P T) ≤ ε)
    (hl : x^96 ≤ l) (hl' : (l:ℝ) ≤ x^(71*K)) :
    Plans V B N R ρ G (2*(x^72)⁻¹) K l (len l x) := by
  have hx := s.hx
  have hp : 0 < x := by linarith
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  obtain ⟨v,t,h⟩ := layer (j:=j) hx s.hy s.hyx one_pos le_rfl (by rw [one_mul]; exact hk)
  have f := portion hx hl
  obtain ⟨i,n,hi,hn,hc⟩ := s.run hR h hl' f (s.first _)
  have hl0 : (0:ℝ) < len l x := by linarith [f.room hx]
  refine ⟨_,n,⟨by exact_mod_cast hl0,_,_,_,_,h.cut,i,s.hε,?_,?_,hs _ h.nn h.test,hc⟩,hn,?_,rfl⟩
  · exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hi) (by norm_num : (0:ℝ) ≤ 4)) s.hε.le) he
  · rw [← div_eq_inv_mul,le_div_iff₀ (by positivity)]
    have hh : (rounds N:ℝ)*2^24 ≤ x := by linarith [s.hr,Nat.cast_nonneg (α:=ℝ) (rounds N)]
    exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans (by
      rw [← pow_succ']; exact (pow_le_pow_right₀ (by linarith : 1 ≤ x) (by decide)).trans hR)
  · rw [mul_right_comm,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    exact f.pay hx
end Comparison.Lifting
