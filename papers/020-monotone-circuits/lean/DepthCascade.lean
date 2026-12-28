import DepthLast

/-! A finite certificate of the numerical choices at all mask levels.
The proof consumes it once per level, advancing the joint law and
simultaneously composing the reverse-order query strategies. -/
noncomputable section
namespace Comparison.Depth
open Finset Frag
open scoped Classical

inductive Cascade (V B : Type) [Fintype V] [DecidableEq V] [Fintype B] (N : ℕ)
    (R ρ p b ε : ℝ) : ∀ {r v t : ℝ}, Cut r v t p → ℕ → ℕ → ℝ → ℝ → ℕ → ℕ → Prop
 | last {r v t d η : ℝ} {l L : ℕ} {h : Cut r v t p}
    (loss : Cut.inflate t p l * d * ((cut N (4*L))⁻¹ * η) ≤ ε)
    (fin : EndCost V B R ρ v (Cut.inflate t p l * b) ε L) :
    Cascade V B N R ρ p b ε h l L d η 1 L
 | grow {r v t d η r' v' t' q a : ℝ} {l L L' u k j n : ℕ}
    {h : Cut r v t p} {h' : Cut r' v' t' p}
    (loss : Cut.inflate t p l * d * ((cut N (4*L))⁻¹ * η) ≤ ε)
    (rate : v*q = r')
    (bill : ThinCost B u k L ρ (Cut.inflate t p l * b/ε) q ε a)
    (weak : WeakTest V B u k a (Cut.test r' v' t' p) ε)
    (tail : Cascade V B N R ρ p b ε h' L L' (Cut.inflate t p l * b)
      (tiny L + cut N (2*L)) j n) :
    Cascade V B N R ρ p b ε h l L d η (j+1) (L+n)

def Finish (g : ℕ → Finset V → (V → B) → Prop) (n : ℕ) :=
  ∃ i L, i + L ≤ n ∧ Solves (g i) L

variable {V B X Z : Type} [Fintype V] [DecidableEq V] [Fintype B] [Nonempty B]
    [DecidableEq B] [Fintype X] [Fintype Z]
    {p v t r b d ε ρ η R : ℝ} {Y : Law (V → B)} {π : Law X}
    {row : X → Finset V} {T : Finset V} {N j n l L : ℕ} {h : Cut r v t p}

theorem Cascade.finish (hc : Cascade V B N R ρ p b ε h l L d η j n)
    (hN : 2 ≤ N) (hn : Fintype.card V ≤ N) (hR : 0 < R)
    (hp : (rounds N : ℝ) * 2^24 ≤ p*R)
    (hcap : Cap R π.wt row) (hoff : ∀ i, 0 < π.wt i → Disjoint (row i) T)
    (hr : 0 < ρ) (hr' : ρ < 1) (hm : Mask ρ Y T)
    (hb : 0 < b) (he : 0 < ε)
    (g : ℕ → Finset V → (V → B) → Prop) (hg : ∀ i l, Step l (g i) (g (i+l)))
    (hd : 0 ≤ d)
    {ξ : Sample Z} {s : Sample (Hall Z V (V → B))}
    (hi : Input Y ξ r b d s) (ban : Z → X → Prop)
    (hban : ξ (fun z => mass π.wt (ban z)) ≤ η)
    (hready : ∀ x, 0 < s.wt x → Ready π row ban L (g 0) h l ε x)
    (hlo : 1/2 + 4*(j:ℝ)*ε ≤ s.mass) :
    Finish g n := by
  induction hc generalizing Z g with
  | @last r v t d η l L h loss fin =>
    obtain ⟨K,hK,_,hs⟩ := two_tags_full hcap π.total hN hn hR hp h.p1 L
    obtain ⟨u,ho,ha,hmu⟩ := hi.move hK hN hd he.le hban hready
    refine ⟨0,L,by omega,ho.final h.vpos h.v1 h.ppos h.p1 hR
      (mul_pos (pow_pos (inv_pos.mpr (sub_pos.mpr h.W1)) _) hb) he hr hr' hm fin ?_ hs ha ?_⟩
    · intro W F hF
      obtain ⟨hs',_,x,hx,rfl⟩ := retained_support hK hN hF
      exact ⟨hs',disjoint_of_subset_left sdiff_subset (hoff x hx)⟩
    · push_cast at hlo
      linarith
  | @grow r v t d η r' v' t' q a l L L' u k j n h h' loss rate bill weak _ ih =>
    obtain ⟨K,hK,hmiss,_⟩ := two_tags_full hcap π.total hN hn hR hp h.p1 L
    obtain ⟨ν,ho,ha,hμ⟩ := hi.move hK hN hd he.le hban hready
    have hd' := mul_nonneg (h.inflate_nn l) hb.le
    obtain ⟨s',hi',hrdy,hlo'⟩ := ho.reseed (L:=L') h.vpos h.v1 h.ppos h.p1 he hd'
      hr hr'.le hm hoff (fun _ _ hF => (retained_support hK hN hF).1)
      ha (hg 0 L) le_rfl bill rate weak h'
    let g' (i : ℕ) := g (i+L)
    have hg' (i l : ℕ) : Step l (g' i) (g' (i+l)) := by
      unfold g'
      rw [add_right_comm i l L]
      exact hg _ _
    have hlo'' : 1/2 + 4*(j:ℝ)*ε ≤ s'.mass := by
      push_cast at hlo
      linarith
    obtain ⟨i,m,hi'',hs⟩ := ih g' hg' hd' hi' (Miss row (retained row K N L))
      hmiss hrdy hlo''
    exact ⟨i+L,m,by omega,hs⟩

end Comparison.Depth
