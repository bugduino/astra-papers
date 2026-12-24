import History

/-! No assumption on the test error X besides its total energy. The
budget is paid on the independently contracted reference at each step. -/
noncomputable section
namespace Candidate
open Finset
open scoped ComplexConjugate

theorem two_cs {a b c d t u : ℝ} (ht : t^2 ≤ a * b) (hu : u^2 ≤ c * d)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (t+u)^2 ≤ (a+c) * (b+d) := by
  have h : 2*t*u ≤ a*d+c*b := by
    have e : (t*u)^2 ≤ a*d*(c*b) := by
      rw [mul_pow]
      exact (mul_le_mul ht hu (sq_nonneg _) (mul_nonneg ha hb)).trans (le_of_eq (by ring))
    by_contra! h
    have hp : 0 ≤ a*d+c*b := add_nonneg (mul_nonneg ha hd) (mul_nonneg hc hb)
    have h' := pow_lt_pow_left₀ h hp (by decide : 2 ≠ 0)
    nlinarith [sq_nonneg (a*d-c*b)]
  nlinarith

/-- State of the two branches, indexed by all draws so far and the
uncontracted coordinates. The index type changes with each step. -/
structure PairState where
  ix : Type
  finite : Fintype ix
  ref : ix → ℂ
  other : ix → ℂ

namespace PairState
attribute [instance] finite

def score (S : PairState) := cross S.ref S.other
def energy (S : PairState) := mass S.other

def advance (S : PairState) {J : Type} [Fintype J] (P : Reject S.ix)
    (Z : Draw S.ix J) : PairState :=
  ⟨J,inferInstance,Z.run S.ref,Z.run (P.keep S.other)⟩

theorem one (S : PairState) {J : Type} [Fintype J] (P : Reject S.ix)
    (Z : Draw S.ix J) :
    (S.advance P Z).energy ≤ S.energy ∧
    ‖S.score - (S.advance P Z).score‖^2 ≤
      mass (P.cut S.ref) * (S.energy - (S.advance P Z).energy) := by
  have eq : S.energy - (S.advance P Z).energy = mass (P.cut S.other) := by
    change mass S.other - mass (Z.run (P.keep S.other)) = _
    rw [Z.energy,P.energy S.other,add_sub_cancel_left]
  refine ⟨sub_nonneg.mp (eq.symm ▸ mass_nn _),?_⟩
  rw [eq]
  change ‖cross S.ref S.other - cross (Z.run S.ref) (Z.run (P.keep S.other))‖^2 ≤ _
  rw [Z.iso, P.split S.ref S.other, add_sub_cancel_left]
  exact cross_sq _ _

inductive Chain (κ : ℝ) (start : PairState) : ℕ → PairState → Prop where
  | startAt : Chain κ start 0 start
  | step {n : ℕ} {S : PairState} {J : Type} [Fintype J]
     (past : Chain κ start n S) (P : Reject S.ix) (Z : Draw S.ix J)
     (budget : mass (P.cut S.ref) ≤ κ) : Chain κ start (n+1) (S.advance P Z)

/-- Sharper telescope, squared. In 538 the local budget is the square
root of R times the bound on the fourth moment of the flattening. -/
theorem telescope {κ : ℝ} {S T : PairState} {n : ℕ}
    (hk : 0 ≤ κ) (path : Chain κ S n T) :
    T.energy ≤ S.energy ∧
    ‖S.score - T.score‖^2 ≤ n * κ * (S.energy - T.energy) := by
  induction path with
  | startAt => simp
  | @step n U J iJ past P Z budget ih =>
    obtain ⟨le, hs⟩ := U.one P Z
    let V := U.advance P Z
    have loc : ‖U.score - V.score‖^2 ≤ κ * (U.energy - V.energy) :=
      hs.trans (mul_le_mul_of_nonneg_right budget (sub_nonneg.mpr le))
    have both := two_cs ih.2 loc (by positivity) (sub_nonneg.mpr ih.1) hk (sub_nonneg.mpr le)
    have triangle : ‖S.score - V.score‖ ≤ ‖S.score - U.score‖ + ‖U.score - V.score‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (S.score - U.score) (U.score - V.score)
    refine ⟨le.trans ih.1,(pow_le_pow_left₀ (norm_nonneg _) triangle 2).trans ?_⟩
    refine both.trans (le_of_eq ?_)
    push_cast
    ring

end PairState
end Candidate
