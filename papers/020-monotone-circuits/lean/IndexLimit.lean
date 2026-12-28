import IndexScale
import ScaleLimit

/-! Uniformity of the width lifting theorem in the search relation,
alphabet and width. -/
noncomputable section
namespace Comparison.Lifting
open Finset Depth Real Filter
open scoped Classical
variable {x a D r G G₁ ε : ℝ} {w k b m N : ℕ}

theorem index_at (hm : 1 < (m:ℝ)) (ha : 0 < a) (ha' : a < 1/8) (he : 8*a ≤ ε)
    (hD : 1 ≤ D) (hn : (N:ℝ) ≤ (m:ℝ)^D) (hmn : m ≤ N) (hkn : k*m ≤ N)
    (hbn : b ≤ N) (hb : 2 ≤ b) (hx : x = (m:ℝ)^(a/192))
    (hx1 : 32 ≤ x) (hlog : (Frag.rounds N:ℝ)*2^25 ≤ x)
    (hc : 2 ≤ x*(a^2/(100*D))) (hx2 : a⁻¹ ≤ x)
    (hr : (x^24)⁻¹ ≤ r) (hr' : r ≤ 1) (hg : 0 < G)
    (hgi : G ≤ b*(1-(x^6)⁻¹)) (hz : 0 < G₁) (hzi : G₁ ≤ b/(1+(x^6)⁻¹))
    (hp : ∀ (B : Type) [Fintype B] [Nonempty B], Fintype.card B = b →
      PostTest N r G (Fin k) (Fin m) B)
    (hs : ∀ (B : Type) [Fintype B] [Nonempty B], Fintype.card B = b →
      ∀ w : ℕ, 0 < w → w ≤ k →
      Switch (Fin k) (Fin m) B ((m:ℝ)^(2*a)) ((m:ℝ)^a) G₁ G r
        (colWidth w x) (switchWidth w x) (fixedWidth w x)) :
    IndexAt k m b (1-ε) := by
  intro B A L _ _ _ hB Rel ht dag
  letI : DecidableEq B := Classical.decEq B
  have hm' : 1 < m := by exact_mod_cast hm
  haveI : NeZero m := ⟨by omega⟩
  let w := width ht
  have hw : w ≤ k := by simpa [w] using width_le_card ht
  have hn' : Fintype.card (Fin k × Fin m) ≤ N := by simpa using hkn
  have hN : 2 ≤ N := hb.trans hbn
  have hb' : Fintype.card ((Fin k × Fin m) × B) ≤ N^2 := by
    rw [sq,Fintype.card_prod (α := Fin k × Fin m),hB]
    exact Nat.mul_le_mul hn' hbn
  have hx0 : 0 < x := by linarith
  have hx3 : 1 < x := by linarith
  by_cases hw0 : w = 0
  · haveI : Nonempty L := ⟨dag.root⟩
    rw [show width ht = 0 from hw0,Nat.cast_zero,mul_zero,rpow_zero]
    exact_mod_cast (Fintype.card_pos (α := L))
  have hw1 := Nat.pos_of_ne_zero hw0
  have hcost := sample_cost hx1 hlog hr
  have hm0 : 0 < (m:ℝ) := by linarith
  have ii : Inputs (Fin k) (Fin m) B ((m:ℝ)^a) ((m:ℝ)^(2*a)) G₁ G r (x^48)⁻¹
      (loss m a w) (x^6)⁻¹ N (fixedWidth w x) (limit a w) (colWidth w x) (switchWidth w x) := by
    refine ⟨hn',by positivity,hg,by positivity,inv_lt_one_of_one_lt₀
      (one_lt_pow₀ hx3 (by decide)),?_,?_,by positivity,inv_le_one_of_one_le₀
      (one_le_pow₀ hx3.le),lt_of_lt_of_le (by positivity) hr,hr',?_,?_,hp B hB,
      hs B hB _ hw1 hw,?_,?_⟩
    · simpa using initial_row hm ha' hx1 hx
    · rwa [hB]
    · rw [power_scale hm hx 192 (by push_cast; ring)]
      exact hcost.1
    · rw [power_scale hm hx 192 (by push_cast; ring)]
      exact hcost.2
    · exact fun S f => index_rows S f hm (by simp) ha ha' hw1 hD hN hn hn' hx hx1 hlog hc
        (Nat.floor_le (by positivity))
    · exact fun S g => index_columns S g hm ha ha' hw1 hx1 (by rwa [hB]) hN
        (by exact_mod_cast hmn) hb' hlog hz (by rwa [hB])
  by_contra! hlt
  have hq : (switchWidth w x:ℝ) ≤ a*w := by
    have hh := Nat.floor_le (by positivity : 0 ≤ (w:ℝ)/x^12)
    apply hh.trans
    rw [div_eq_mul_inv,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg w)
    exact inv_le_of_inv_le₀ ha (hx2.trans (by simpa using pow_le_pow_right₀ hx3.le (show 1 ≤ 12 by decide)))
  exact not_le.mpr (width_cost ha ha' hw1 hq) (finite_width ii ht dag
    (tiny_overhead hm ha he hx hw1 hlt))
