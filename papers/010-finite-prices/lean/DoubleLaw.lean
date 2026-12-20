import DoubleBudget
namespace Astra.Finite.Packed
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000
open Classical Finset Bank
variable {i o l B C : ℕ}

abbrev Site (l : ℕ) := Fin (5*l+1)
def cap (l B) := depthCap (Site l) B
abbrev Left (i l B : ℕ) := Sample (I i) (Rows i) (grid (cap l B)) (steps i)
abbrev Right (o l B : ℕ) := Sample (Fixed.Bits o) (Fixed.Labels o) (grid (cap l B)) (Fixed.d o)
abbrev Seeds (i o l B : ℕ) := X i × Left i l B × Right o l B

variable {cfg : Setup i} (couple : ∀ x, Pairing cfg l o x)
def testPrice (B : ℕ) (u : Seeds i o l B) : Astra.V (Site l) :=
  (couple u.1).prices u.2.1 u.2.2

structure Statement (i o l B : ℕ) (price : Seeds i o l B → Astra.V (Site l)) : Prop where
  live : Nonempty (Seeds i o l B)
  integer : ∀ u, Integral (price u)
  bounded : ∀ u j, |price u j| ≤
    (2:ℝ)^digits (5*l+1) (steps i) (cap l B) + 2^digits (5*l+1) (Fixed.d o) (cap l B)
  additions : ∀ t, 1 ≤ t → t ≤ tolerance B → ∀ f, Eligible f B (n i*r i) (r i) →
    Rate (fun u => Success (CNF.flagged l) f t (price u)) (6/2^rare i)
  depth : ∀ t, 1 ≤ t → t ≤ tolerance B → ∀ f a b, Rational (Site l) a b f →
    (a ≤ 10*Fixed.r o ∨ b ≤ 2^Fixed.r o) →
    Rate (fun u => Success (CNF.flagged l) f t (price u)) (4/2^Fixed.r o)

theorem combined (hi : Fits C l i) (ho : Fixed.factor l * Fixed.dist o ≤ l)
    (len : 5*l+1 ≤ B) : Statement i o l B (testPrice couple B) := by
  have sm : M i ≤ 5*l+1 := by have := hi.2.2.1; omega
  have small := (Fixed.budget ho).1
  have sz : Fintype.card (Site l) ≤ B := by rw [Fintype.card_fin]; exact len
  have ne := live cfg.big
  have nl := seeds (I i) (Rows i) (cap l B) (steps i)
  have nr := seeds (Fixed.Bits o) (Fixed.Labels o) (cap l B) (Fixed.d o)
  refine ⟨⟨Classical.choice ne,Classical.choice nl,Classical.choice nr⟩,
    fun z => (couple z.1).whole z.2.1 z.2.2,?_,?_,?_⟩
  · intro z j
    have ra : Fintype.card (Rows i) ≤ 2*Fintype.card (Site l) := by
      rw [Fintype.card_fin]; have := rows cfg.big; omega
    have rb : Fintype.card (Fixed.Labels o) ≤ 2*Fintype.card (Site l) := by
      rw [Fixed.number,Fintype.card_fin]; unfold Fixed.M at small; omega
    have ha : bound i ≤ (2^Fintype.card (Site l))^402 := by
      rw [Fintype.card_fin]
      refine le_trans ?_ (Nat.le_self_pow (by decide) _)
      exact max_le (Nat.two_pow_pos _) (Nat.pow_le_pow_right (by decide) ((w_le cfg.big).trans sm))
    have hh := (couple z.1).cap z.2.1 z.2.2 ra rb ha (Nat.one_le_pow _ _ (by positivity)) j
    rw [Fintype.card_fin] at hh
    exact hh
  · intro t h1 h2 f small
    refine average cfg.exceptions (fun x hx => by_right ?_)
    intro b
    have res := (couple x).shared (CNF.binary_flagged l) b (limits cfg.big)
      hx.1 hx.2 sz h1 h2 small
    exact res.reindex
  · intro t h1 h2 f a b cf sh
    refine by_left (fun x => by_left ?_)
    intro y
    have step : Fixed.d o ≤ Fintype.card (Fixed.Bits o) := Fixed.step_bound o |>.trans
      (show Fixed.M o ≤ Fintype.card (Fixed.Bits o) from (Fixed.whole o).ge)
    have cost : 10*Fixed.r o ≤ Fintype.card (Fixed.Bits o) :=
      (Fixed.shift_bound o).trans (Fixed.whole o).ge
    have room := Fixed.occupancy o
    rw [←Fixed.amount] at room
    have res := (couple x).depth (CNF.binary_flagged l) y (Fixed.spaced o) (Fixed.enough o)
      step cost (Fixed.exp_bound o) room sz h1 h2 cf sh
    exact res.reindex

#print axioms combined
end
end Astra.Finite.Packed
