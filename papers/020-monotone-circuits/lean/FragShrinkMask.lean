import FragShrink
import FragRepair

/-! Mask-shrink and restoration of a genuine independent product law.
Entropy is in nats. For the paper's binary case put t=2q/r and C=2^h. -/
noncomputable section
namespace Frag
open Comparison Finset
open scoped Classical
variable {V B : Type} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
  [Nonempty B] {P Q : Law (V → B)} {r C t δ : ℝ} {T : Finset V}

theorem mask_shrink (h : Mask r P T) (hr : 0 < r) (hr1 : r < 1) (hc : 0 < C)
    (hd : ∀ y, Q.wt y ≤ C * P.wt y) (ht : 0 < t) (ht1 : t ≤ 1) (w : V → B) :
    ∃ K : Finset V → (V → B) → ℝ, (∀ W y, 0 ≤ K W y) ∧ (∀ y, ∑ W, K W y = Q.wt y) ∧
      (∀ W y, 0 < K W y → ∀ i ∈ W \ T, y i = w i) ∧
      Sparse.kl (fun W => ∑ y, K W y) (ber (r/Fintype.card B*t)) ≤ t * Real.log (2*C) := by
  obtain ⟨K,hn,hm,hcap,hs⟩ := h.agreement hr hc.le hd w
  let L (U : Finset V) (y : V → B) := thinned t (fun W => K W y) U
  have hp : 0 < r/Fintype.card B := by positivity
  have h1 : r/Fintype.card B < 1 := (div_lt_one (by positivity)).mpr
    (hr1.trans_le (by exact_mod_cast Fintype.card_pos))
  refine ⟨L,fun U y => thinned_nn ht ht1 (fun W => hn W y) U,?_,?_,?_⟩
  · intro y
    unfold L thinned
    rw [push_mass,Fintype.sum_prod_type]
    simp [← mul_sum,ber_sum,hm]
  · intro U y hy i hi
    obtain ⟨⟨W,A⟩,ha,rfl⟩ := push_pos hy
    exact hs W y (pos_of_mul_pos_left ha (ber_nn ht.le ht1 _)) i
      (mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hi).1).1,(mem_sdiff.mp hi).2⟩)
  · let μ (W : Finset V) := ∑ y, K W y
    have hh : ∑ W, μ W = 1 := by unfold μ; rw [sum_comm]; simp [hm,Q.total]
    have he : (fun W => ∑ y, L W y) = thinned t μ := by
      funext U
      unfold L thinned push μ
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      split
      · simp [sum_mul]
      · simp
    rw [he]
    exact shrink ht ht1 hp h1 (by positivity) (fun W => sum_nonneg fun y _ => hn W y) hh hcap

theorem mask_coupling (h : Mask r P T) (hr : 0 < r) (hr1 : r < 1) (hc : 0 < C)
    (hd : ∀ y, Q.wt y ≤ C * P.wt y) (ht : 0 < t) (ht1 : t ≤ 1)
    (hδ : 0 < δ) (he : t * Real.log (2*C) ≤ δ^2) (w : V → B) :
    ∃ L : Finset V → (V → B) → ℝ, (∀ W y, 0 ≤ L W y) ∧
      (∀ W, ∑ y, L W y = ber (r/Fintype.card B*t) W) ∧
      (∀ y, ∑ W, L W y = Q.wt y) ∧
      1-2*δ ≤ ∑ W, mass (L W) (fun y => ∀ i ∈ W \ T, y i = w i) := by
  obtain ⟨K,hn,hm,hs,hk⟩ := mask_shrink h hr hr1 hc hd ht ht1 w
  have hp : 0 < r/Fintype.card B := by positivity
  have h1 : r/Fintype.card B < 1 := (div_lt_one (by positivity)).mpr
    (hr1.trans_le (by exact_mod_cast Fintype.card_pos))
  exact repair hn (fun _ => rfl) hm Q.total (Sparse.ber_pos (mul_pos hp ht)
    ((mul_le_of_le_one_right hp.le ht1).trans_lt h1)) (ber_sum _ _) hδ (hk.trans he) _ hs

end Frag
