import FragShrinkMask
import FragShatter

/-! Shattering a spread law after a change of measure on words. -/
noncomputable section
namespace Frag
open Comparison Finset
open scoped Classical
variable {V B : Type} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
  [Nonempty B] {P Q : Law (V → B)} {r C t δ R : ℝ} {T : Finset V}

theorem mask_follows (h : Mask r P T) (hr : 0 < r) (hr1 : r < 1) (hc : 0 < C)
    (hd : ∀ y, Q.wt y ≤ C * P.wt y) (ht : 0 < t) (ht1 : t ≤ 1)
    (hδ : 0 < δ) (he : t * Real.log (2*C) ≤ δ^2) :
    Follows (fun y => 0 < Q.wt y) T (r/Fintype.card B*t) (2*δ) := by
  intro w
  obtain ⟨L,hn,hw,hy,hcost⟩ := mask_coupling h hr hr1 hc hd ht ht1 hδ he w
  rw [fail_mass,mass_neg,ber_sum]
  refine sub_le_comm.mp (le_trans hcost ?_)
  refine sum_le_sum fun W _ => ?_
  split
  · rw [← hw]
    exact mass_le (hn _) _
  · rename_i hbad
    by_contra! hpos
    obtain ⟨y,hp,ha⟩ := mass_pos hpos
    refine hbad ⟨y,?_,ha⟩
    change 0 < Q.wt y
    rw [← hy]
    exact hp.trans_le (single_le_sum (fun U _ => hn U y) (mem_univ W))

theorem mask_spread_shatter {μ : Finset V → ℝ}
    (h : Mask r P T) (hr : 0 < r) (hr1 : r < 1) (hc : 0 < C)
    (hd : ∀ y, Q.wt y ≤ C * P.wt y) (ht : 0 < t) (ht1 : t ≤ 1)
    (hδ : 0 < δ) (he : t * Real.log (2*C) ≤ δ^2) (hR : 0 < R) (hs : Spread R μ)
    (hbudget : (rounds (Fintype.card V) : ℝ) * 2^24 ≤
      r / Fintype.card B * t / Fintype.card B * R) :
    mass μ (fun U => ¬ Shatter (fun y => 0 < Q.wt y) T U) ≤ 8*δ := by
  have hh : r / Fintype.card B * t ≤ 1 :=
    (mul_le_of_le_one_right (by positivity) ht1).trans (rate_le_one hr1.le B)
  refine (shatter_spread (mask_follows h hr hr1 hc hd ht ht1 hδ he) (by positivity)
    hh (by positivity) hR hs hbudget).trans (by linarith)

end Frag
