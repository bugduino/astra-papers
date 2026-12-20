import Context10
import Unroll
import DepthTest
namespace Astra.Finite
noncomputable section
open Classical
variable {J : Type} [Fintype J] {l n p : ℕ} {f : Fn J}

def threshold : ℕ → ℕ
  | 0 => 1
  | i+1 => threshold i + (threshold i + 1)/2

lemma threshold_pos (p : ℕ) : 0 < threshold p := by
  induction p with
  | zero => decide
  | succ p ih => rw [threshold]; omega

lemma doubles (p : ℕ) : 2^p ≤ threshold (2*p) := by
  induction p with
  | zero => decide
  | succ p ih =>
    rw [Nat.mul_succ 2 p,pow_succ,threshold,threshold]
    omega

lemma rebalance (p : ℕ) (u : Formula J l f) (h : l ≤ threshold p) : Fast (5*p) f := by
  induction p generalizing l f with
  | zero =>
    rw [threshold] at h
    cases u with
    | leaf a b => exact a
    | pair o ha hb => have := ha.pos; have := hb.pos; omega
  | succ p ih =>
    rw [Nat.mul_succ]
    by_cases small : l ≤ threshold p
    · exact (ih u small).mono (by omega)
    rw [threshold] at h
    have := threshold_pos p
    obtain ⟨k,m,x,lo,hi,e,hx,a,b,c,ha,hb,hc,rfl⟩ :=
      cut (p:=(threshold p - 1)/2) u (by omega)
    have mk := ih hx (by omega)
    have part {z} (q : Okay J m (some z)) : Fast (5*p) z := by
      obtain ⟨j,le,v⟩ := q z rfl
      exact ih v (by omega)
    have s : Fast (5*p+1) (WithOp .plus x a) := by
      cases a with
      | none => exact mk.up
      | some v => exact mk.plus (part ha)
    have t : Fast (5*p+4) (WithOp .low (WithOp .plus x a) b) := by
      cases b with
      | none => exact s.mono (by omega)
      | some v => exact s.minimum (part hb).up
    cases c with
    | none => exact t.up
    | some v => exact t.maximum ((part hc).mono (by omega))

theorem Rational.compile_depth (u : Rational J n l f) : ∃ b, Built n b ∧ Tracks n f b := by
  obtain ⟨a,v⟩ := simulate u
  exact v.track v.fast v.cost

theorem Rational.compile_formula (u : Rational J n l f) (h : l ≤ 2^p) :
    ∃ b, Built (10*p) b ∧ Tracks (10*p) f b := by
  obtain ⟨a,v⟩ := simulate u
  have bal := rebalance _ v.form (h.trans (doubles p))
  rw [← mul_assoc,show 5*2=10 by decide] at bal
  exact v.track bal (h.trans (Nat.pow_le_pow_right (by decide) (by omega)))

end
end Astra.Finite
