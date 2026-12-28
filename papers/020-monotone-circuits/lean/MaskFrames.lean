import MaskScale
import MaskPostCost
import FragThin
import FragWeak

/-! Mask and posterior tests with all constants fixed before the
input length, the alphabet and the relation are given. -/
noncomputable section
namespace Comparison.Lifting
open Depth Frag Real Filter
open scoped Classical
variable {m x a D ξ ν ρ ε y : ℝ} {K N : ℕ}

theorem scale_eq (hm : 1 < m) (hx : x = m^(a/192)) (i : ℕ) {z : ℝ}
    (hi : a/192*i = z) : m^z = x^i := by
  rw [← hi,rpow_mul_natCast (by linarith),hx]

theorem make_frame {V B : Type} [Fintype V] [DecidableEq V] [Fintype B] [Nonempty B]
    (s : Room V B N x y (m^(-ξ)) ε)
    (hm : 1 < m) (hx : x = m^(a/192)) (hK : 0 < K)
    (hk : y^(3*K) ≤ x^3) (he : 4*(K:ℝ)*ε ≤ 1/2) (hn : (N:ℝ) ≤ x^(71*K))
    (hr : y⁻¹ ≤ m^(-ξ))
    (hs : ∀ p : ℝ, 0 ≤ p → p ≤ m^(-ξ) → ∀ T : Finset V, ∀ P : Law (V → B),
      Local (Fintype.card B/exp (m^(-ν))) P T → fail p (Post N (m^(-ξ)) P T) ≤ ε) :
    Frame V B N K m a ξ ν := by
  have hp : 0 < m := by linarith
  have hb : (0:ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  constructor
  · intro T Y h
    exact (hs _ (by positivity) le_rfl _ _ h).trans (by linarith [s.he])
  intro R G hR hg _ l hl hl'
  rw [scale_eq hm hx 96 (by push_cast; ring)] at hl
  rw [scale_eq hm hx 192 (by push_cast; ring)] at hR
  rw [show -3*a/8 = -(3*a/8) by ring,rpow_neg hp.le (3*a/8),
    scale_eq hm hx 72 (z:=3*a/8) (by push_cast; ring),
    scale_eq hm hx 24 (z:=a/8) (by push_cast; ring),
    scale_eq hm hx 96 (z:=a/2) (by push_cast; ring)]
  refine s.plan hR hK hk he ?_ hl ((Nat.cast_le.mpr hl').trans hn)
  intro p h0 h1 T Y h
  apply hs _ h0 (h1.trans hr)
  intro F hd w
  have hu := h _ hd w
  have hh := hu.trans (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hg F.card))
  exact hh.trans (by linarith [(mass_nn Y.nn _).trans hh])

theorem frames (hD : 1 ≤ D) (ha : 0 < a) : Frames D a := by
  obtain ⟨K,ω,hK,hω,hω',_,hωK,hDK⟩ := count_levels ha hD
  have hd : 0 < D := by linarith
  obtain ⟨ξ₀,hξ₀,hthin⟩ := thin_uniform hd hω
  let ξ := min ξ₀ ω / 2
  have hξ : 0 < ξ := by unfold ξ; positivity
  have hξω : ξ < ω := by unfold ξ; linarith [min_le_right ξ₀ ω]
  obtain ⟨τ₁,hτ₁,ht⟩ := hthin ξ hξ (by unfold ξ; linarith [min_le_left ξ₀ ω])
  obtain ⟨ν,τ₂,hν,hν',hτ₂,hτ₂',hp⟩ := post_uniform hξ (weak_uniform hd (half_pos hξ))
  let τ := min τ₁ τ₂
  have hτ : 0 < τ := by unfold τ; positivity
  have hτ' : τ < ξ := lt_of_le_of_lt (min_le_right _ _) hτ₂'
  let ε := 1/16/(K:ℝ)
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε ≤ 1/16 := div_le_self (by norm_num) (by exact_mod_cast hK)
  have heK : 4*(K:ℝ)*ε ≤ 1/2 := by
    unfold ε
    have hh := div_mul_cancel₀ ((1:ℝ)/16) (by positivity : 0 < (K:ℝ)).ne'
    linarith
  refine ⟨K,ξ,ν,τ,hK,hξ,by linarith,hν,by linarith,hτ,hτ',?_⟩
  filter_upwards [space_uniform hD (by positivity : 0 < a/192) he he',ht ε he,hp ε he,
    eventually_gt_atTop 1,(tendsto_rpow_atTop hω).eventually (eventually_ge_atTop 32)]
    with m hspace ht' hp' hm hy
  intro V B _ _ _ _ _ N hv hmN hn hb hb'
  have hm0 : 0 < m := by linarith
  have hx : m^ω ≤ m^(a/192) := rpow_le_rpow_of_exponent_le hm.le hω'
  have hr : (m^ω)⁻¹ ≤ m^(-ξ) := by
    rw [← rpow_neg hm0.le]
    exact rpow_le_rpow_of_exponent_le hm.le (by linarith)
  have hs : Room V B N (m^(a/192)) (m^ω) (m^(-ξ)) ε := by
    refine ⟨hspace _ hmN hn,hy,hx,(inv_anti₀ (by positivity) hx).trans hr,hv,
      hb'.trans (rpow_le_rpow_of_exponent_le hm.le (by linarith)),?_⟩
    have hh := ht' V B ((Nat.cast_le.mpr hv).trans hn) hb
      (hb'.trans (rpow_le_rpow_of_exponent_le hm.le (min_le_left _ _)))
    rw [rpow_neg hm0.le ω] at hh
    exact hh
  refine make_frame hs hm rfl hK ?_ heK ?_ hr (hp' V B N hv hmN hn hb
    (hb'.trans (rpow_le_rpow_of_exponent_le hm.le (min_le_right _ _))))
  · rw [← rpow_mul_natCast hm0.le,← rpow_mul_natCast hm0.le]
    apply rpow_le_rpow_of_exponent_le hm.le
    push_cast
    linarith
  · rw [← rpow_mul_natCast hm0.le]
    apply hn.trans
    apply rpow_le_rpow_of_exponent_le hm.le
    push_cast
    exact hDK

end Comparison.Lifting
