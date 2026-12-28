import DepthThin

/-! Second-tag exclusion. Its average is controlled under the reference
distribution of the preceding tag. No independence of surviving masks
is required. -/
noncomputable section
namespace Comparison.Depth
open Finset Frag
open scoped Classical
variable {V Y Z X : Type} [Fintype V] [DecidableEq V] [Fintype Y] [Fintype Z] [Fintype X]
    {p v t r b d ε η : ℝ} {P : Law Y} {π : Law X} {ξ : Sample Z}
    {row : X → Finset V} {ban : Z → X → Prop}
    {h : Cut r v t p} {s : Sample (Hall Z V Y)}
    {N L l : ℕ} {K : Finset V → X × X → ℝ} {goal : Finset V → Y → Prop}

def Transfer (π : Law X) (row : X → Finset V) (ban : Z → X → Prop)
    (L : ℕ) (goal : Finset V → Y → Prop) (x : Hall Z V Y) (a : Masks V) :=
  ∀ F, F.card ≤ L → F ⊆ a.1 → ∀ i, 0 < π.wt i → ¬ ban x.1 i →
    row i \ a.2 = F → goal F x.2.2

def Ready (π : Law X) (row : X → Finset V) (ban : Z → X → Prop)
    (L : ℕ) (goal : Finset V → Y → Prop) (h : Cut r v t p)
    (l : ℕ) (ε : ℝ) (x : Hall Z V Y) :=
  ∃ S : Finset V, S.card ≤ l ∧
    (h.act x.2.1 S).prob (fun a => ¬ Transfer π row ban L goal x a) ≤ ε

def Active (ret : Finset V → Finset V → Prop) (goal : Finset V → Y → Prop)
    (s : Sample (Pair V Y)) :=
  ∀ a y, 0 < s.wt (a,y) → ∀ F, ret a.2 F → F ⊆ a.1 → goal F y

def Miss (row : X → Finset V) (ret : Finset V → Finset V → Prop)
    (W : Finset V) (x : X) := ¬ ∃ F, ret W F ∧ F ⊆ row x

def tagged (π : Law X) (row : X → Finset V) (ban : Z → X → Prop)
    (ret : Finset V → Finset V → Prop) (z : Z) (W : Finset V) :=
  ∀ F, ret W F → ∃ i, 0 < π.wt i ∧ ¬ ban z i ∧ row i \ W = F

omit [Fintype Z] in
lemma tag_exclusion (hk : Tags row π.wt (fun _ => 0) L p 1 (tiny L/20) K)
    (hp : 0 < p) (hp1 : p ≤ 1) (hN : 2 ≤ N) (z : Z) :
    draw p (ind fun W => ¬ tagged π row ban (retained row K N L) z W) ≤
      (cut N (4*L))⁻¹ * mass π.wt (ban z) := by
  rw [draw_bad,inv_mul_eq_div,le_div_iff₀ (cut_pos hN _),mul_comm]
  let f (W : Finset V) := mass (K W) (fun a => ban z a.2)
  have he : ∑ W, ber p W * f W ≤ mass π.wt (ban z) := by
    have hh := hk.snd (ind (ban z)) (ind_nn _)
    rw [one_mul,← mass_ind] at hh
    simpa only [f,mass_ind,ind] using hh
  refine le_trans (markov hp.le hp1 (fun _ => mass_nn (hk.nn _) _) ?_) he
  intro W hbad
  unfold tagged at hbad
  push_neg at hbad
  obtain ⟨F,hF,h⟩ := hbad
  refine hF.trans (mass_subset (hk.nn W) ?_)
  intro a ha he
  exact by_contra fun hn => h _ (hk.good _ _ ha).right hn he

lemma Input.move (hi : Input P ξ r b d s)
    (hk : Tags row π.wt (fun _ => 0) L p 1 (tiny L/20) K)
    (hN : 2 ≤ N) (hd : 0 ≤ d) (he : 0 ≤ ε)
    (hb : ξ (fun z => mass π.wt (ban z)) ≤ η)
    (hg : ∀ x, 0 < s.wt x → Ready π row ban L goal h l ε x) :
    ∃ u : Sample (Pair V Y), Output P v p b (Cut.inflate t p l * b) u ∧
      Active (retained row K N L) goal u ∧
      s.mass - (ε + Cut.inflate t p l * d * ((cut N (4*L))⁻¹ * η)) ≤ u.mass := by
  have he' : ∀ x, ∃ S : Finset V, 0 < s.wt x → S.card ≤ l ∧
      (h.act x.2.1 S).prob (fun a => ¬ Transfer π row ban L goal x a) ≤ ε := by
    intro x
    by_cases hx : 0 < s.wt x
    · obtain ⟨S,hs⟩ := hg x hx
      exact ⟨S,fun _ => hs⟩
    exact ⟨∅,fun hy => False.elim (hx hy)⟩
  choose S hs using he'
  let Q := Transfer π row ban L goal
  let B (z : Z) (W : Finset V) := ¬ tagged π row ban (retained row K N L) z W
  let G (x : Hall Z V Y) (a : Masks V) := Q x a ∧ ¬ B x.1 a.2
  have hl := fun x hx => (hs x hx).1
  refine ⟨_,hi.output h hl G,?_,?_⟩
  · intro a y hu F hf ha
    obtain ⟨x,_,hx⟩ := Sample.bind_pos hu
    obtain ⟨⟨hQ,hB⟩,hy⟩ := advance_pos hx
    obtain ⟨i,hi,hban,hf'⟩ := (not_not.mp hB) _ hf
    change y = x.2.2 at hy
    exact hy.symm ▸ hQ _ (retained_support hk hN hf).1 ha _ hi hban hf'
  · refine le_trans (sub_le_sub_left (add_le_add_left
      (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (h.inflate_nn l) hd)) _) _)
      (hi.transition h he hl B Q (fun x hx => (hs x hx).2))
    refine le_trans (ξ.le fun z _ => tag_exclusion (ban:=ban) hk h.ppos h.p1 hN z) ?_
    rw [ξ.mul]
    exact mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (cut_pos hN _).le)

end Comparison.Depth
