import Verifier
namespace Astra
noncomputable section
open Classical Finset
variable {N L T : ℕ}

namespace Layout
/-- Loop index sets for a direct verifier. All slots are computed once.
Slot work scans the candidate and the earlier positions against the names.
Axis work tests one cell against one bucket. Matrix work adds one term. -/
abbrev SlotWork (s : Layout) := Fin s.l × Fin s.t × s.Pos × s.Pos × Fin s.d
abbrev AxisWork (s : Layout) := Fin 2 × Fin s.r × Fin 4 × Fin s.q × Fin s.r
abbrev MatrixWork (s : Layout) := Fin s.l × Fin s.b × Fin s.a × Fin s.t × Fin (2*s.k)

def scans (s : Layout) := Fintype.card s.SlotWork + Fintype.card s.AxisWork +
  Fintype.card s.MatrixWork

lemma scans_eq (s : Layout) :
    s.scans = s.l*(s.t*((s.r*s.r)*((s.r*s.r)*s.d))) + 2*(s.r*(4*(s.q*s.r))) +
      s.l*(s.b*(s.a*(s.t*(2*s.k)))) := by
  simp [scans,SlotWork,AxisWork,MatrixWork,Fintype.card_prod]
end Layout

namespace Scales
theorem scans_le (hl : 0 < L) (ht : 0 < T) (hn : 128 * side L T ^ 3 ≤ N) :
    (param L T hl ht).scans ≤ 10*N^5 := by
  let s := param L T hl ht
  have bound {b i j : ℕ} (hb : b ≤ 2^211) (hi : i ≤ 12) (hj : j ≤ 6) :
      b*L^i*T^j ≤ N := by
    refine le_trans ?_ hn
    rw [show 128 * side L T ^ 3 = 2^211*L^12*T^6 by unfold side; ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul hb (Nat.pow_le_pow_right hl hi)) (Nat.pow_le_pow_right ht hj)
  have hr : s.r ≤ N := bound (by norm_num) (by decide) (by decide)
  have hq : s.q ≤ N := bound (by norm_num) (by decide) (by decide)
  have hh : s.l ≤ N := bound (by norm_num) (by decide) (by decide)
  have hb : s.b ≤ N := bound (by norm_num) (by decide) (by decide)
  have hu : s.t ≤ N := bound (by norm_num) (by decide) (by decide)
  have ha : s.a ≤ N := by
    simpa [s,param] using bound (b:=2^6) (i:=1) (j:=2) (by norm_num) (by decide) (by decide)
  have hk : 2*s.k ≤ N := by
    rw [show 2*s.k = 2^39*L^3*T^2 by unfold s param; dsimp; ring]
    exact bound (by norm_num) (by decide) (by decide)
  have hc : s.r*s.r ≤ N := by
    rw [show s.r*s.r = 2^204*L^12*T^6 by simp only [s,param]; ring]
    exact bound (by norm_num) (by decide) (by decide)
  have hd : s.d ≤ N := by
    simpa [s,param] using bound (b:=8) (i:=1) (j:=0) (by norm_num) (by decide) (by decide)
  have hn' : 0 < N := s.rp.trans_le hr
  rw [Layout.scans_eq]
  change s.l*(s.t*((s.r*s.r)*((s.r*s.r)*s.d))) + 2*(s.r*(4*(s.q*s.r))) +
    s.l*(s.b*(s.a*(s.t*(2*s.k)))) ≤ _
  calc
    _ ≤ N*(N*(N*(N*N))) + 2*(N*(4*(N*N))) + N*(N*(N*(N*N))) := by
      exact Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul hh (Nat.mul_le_mul hu (Nat.mul_le_mul hc (Nat.mul_le_mul hc hd))))
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul hr (Nat.mul_le_mul_left _ (Nat.mul_le_mul hq hr)))))
        (Nat.mul_le_mul hh (Nat.mul_le_mul hb (Nat.mul_le_mul ha (Nat.mul_le_mul hu hk))))
    _ ≤ _ := by nlinarith only [Nat.pow_le_pow_right hn' (show 3 ≤ 5 by decide)]

theorem work (h : threshold ≤ N) : (layout h).scans ≤ 10*N^5 :=
  scans_le (chosen_pos h) (by positivity) (chosen_fits h)
end Scales

namespace CNF
lemma parsed_size {z : Bits L} {x : Bits (4*L)} (h : parse z x) :
    let v := (header L).get (window z 0 (front L))
    front L + v.2.val * stride L ≤ L := by
  have hh := h.1
  dsimp only at hh ⊢
  omega
end CNF
#print axioms Scales.work
#print axioms CNF.parsed_size
end
end Astra
