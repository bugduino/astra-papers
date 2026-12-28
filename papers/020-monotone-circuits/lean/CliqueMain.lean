import SimplePromise
import DepthTransport
import IndexJoint

/-! Theorems 6.1 and 7.1, their alphabet extension, Theorem 1.1 on
simple undirected inputs, and the general leading bound of Section 8. -/
namespace Comparison

theorem index_lifting : Lifting.JointIndex :=
  Lifting.joint_from_frames Depth.from_frames

theorem triangle_index : TriangleIndex := index_lifting.width

namespace Direct
open Finset Filter Real
noncomputable section
variable {δ ε : ℝ}

/-- Theorem 1.1 in epsilon form. bo = true specifies Boolean circuits.
ex = true specifies all-input clique and is available when k = c + 1.
The normalized discrepancy is invariant under a change of log base. -/
theorem clique_limit (hd : 0 < δ) (hd' : δ < 1)
    (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V],
      Fintype.card V = N → ∀ {c k : ℕ}, 2 ≤ c → c < k → (k : ℝ) ≤ (N : ℝ)^(1-δ) →
      ∀ bo ex : Bool, (ex = true → k = c+1) →
      error N k c (simpleMinimum V k c bo ex) ≤ ε := by
  let η := min ε 1
  have hp : 0 < η := lt_min he (by norm_num)
  filter_upwards [uniform_upper hd hp, large_ratio hd 1,
    uniform_lower triangle_index hd hd' hp (min_le_right _ _)]
    with N hu hr hl V _ _ hV c k hc hck hk bo ex hex
  obtain ⟨hkn,hpos,_⟩ := hr k (by omega) hk
  obtain ⟨⟨C,hC⟩,_,hhi⟩ := simple_sandwich hc hck (show 2*k ≤ Fintype.card V by rw [hV]; omega) bo ex hex
  have h := hl c hc hV C hck hk (hC.tests hck)
  refine le_trans (estimate_error (by unfold scale; positivity) ?_ (hhi.trans (hu hV hc hck hk bo ex hex)))
    (min_le_left _ _)
  simpa only [if_true,scale,mul_assoc] using h

/-- Theorem 8.1 lower bound in the power form. It suffices to separate
the two extremal test families on minimal and maximal inputs. -/
theorem clique_leading (hd : 0 < δ) (hd' : δ < 1)
    (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V],
      Fintype.card V = N → ∀ {c k s : ℕ} (C : Circuit (V × V) s), 2 ≤ c → c < k →
      (k : ℝ) ≤ (N : ℝ)^(1-δ) →
      (∀ (K : Finset V) (χ : V → Fin c), K.card = k →
        C.eval (color χ) < C.eval (clique K)) →
      ((N : ℝ)/k) ^ ((1-ε) * (c+1) : ℝ) ≤ s := by
  exact leading_power triangle_index hd hd' he

/-- Logarithmic equivalence to enumeration, uniformly over k. The
absolute difference of the ratio from 1 is at most ε eventually. -/
theorem clique_ratio (hd : 0 < δ) (hd' : δ < 1)
    (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V],
      Fintype.card V = N → ∀ {k : ℕ}, 3 ≤ k → (k : ℝ) ≤ (N : ℝ)^(1-δ) →
      ∀ bo ex : Bool, 0 < log (N.choose k) ∧
      |log (simpleMinimum V k (k-1) bo ex) / log (N.choose k) - 1| ≤ ε := by
  let η := min ε 1
  have hp : 0 < η := lt_min he (by norm_num)
  have he' : η ≤ 1 := min_le_right _ _
  filter_upwards [large_ratio hd (2/η),binomial_upper_limit hd hp,
    leading_log triangle_index hd hd' (by positivity : 0 < η/2) (by linarith)]
    with N hr hu hl V _ _ hV k hk hkn bo ex
  have hk0 : 0 < k := by omega
  have hck : k-1 < k := by omega
  have hc : 2 ≤ k-1 := by omega
  obtain ⟨h2,hpos,hratio⟩ := hr k hk0 hkn
  obtain ⟨⟨C,hC⟩,_,hhi⟩ := simple_sandwich hc hck (show 2*k ≤ Fintype.card V by rw [hV]; omega) bo ex (by intro; omega)
  have h := hl (k-1) hc hV C hck hkn (hC.tests hck)
  have heq : ((k-1 : ℕ) : ℝ) + 1 = k := by exact_mod_cast (show k-1+1 = k by omega)
  simp only [Bool.false_eq_true,if_false,zero_add,heq] at h
  have hl' := binomial_lower_ratio hk0 (show k ≤ N by omega) hpos hp hratio h
  obtain ⟨hb,hu'⟩ := hu hV hk hkn bo ex
  have hhi' := div_le_div_of_nonneg_right hhi hb.le
  have hloss : η ≤ ε := min_le_left _ _
  exact ⟨hb,abs_le.mpr ⟨by linarith, by linarith⟩⟩

end
end Direct
end Comparison
