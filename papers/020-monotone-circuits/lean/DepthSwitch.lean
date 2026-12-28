import DepthRestore

/-! The switch uses the masked marginal only for the history.
The law retained at the end comes from one certified available
part, with no density premise on that law relative to the marginal. -/
noncomputable section
namespace Comparison.Depth
open Finset Frag Real
open scoped Classical
variable {I M B : Type} [Fintype I] [Fintype M] [DecidableEq I] [DecidableEq M]
    [Fintype B] [Nonempty B] [DecidableEq B] [Nonempty M]
    {C T D : Finset (I × M)} {z : I → B} {Y Q : Cols I M B}
    {X : Rows I M} {x ρ A G τ : ℝ} {row col : ℕ → ℝ}
    {N J n k L t i j b q Bmax : ℕ}

def Available (Q : Cols I M B) (S : (I × M → B) → Prop)
    (g : (I × M → B) → ℝ) (b : ℕ) : Permit I M B :=
  fun D U => D.card ≤ b ∧
    ∃ y, 0 < Q.wt y ∧ Inside U (fun u => S u ∧ g y ≤ g u)

omit [Nonempty M] [Nonempty B] [DecidableEq B] in
lemma avoid_common (h : RowState A C T X) : RowState A C (T ∪ C) X :=
  ⟨h.common,fun _ hi => disjoint_union_right.mpr ⟨h.off _ hi,sdiff_disjoint⟩,h.cap⟩

omit [Nonempty M] [Nonempty B] [DecidableEq B] in
theorem switch_pick (hn : Fintype.card (I × M) ≤ N)
    (S : (I × M → B) → Prop) (g : (I × M → B) → ℝ)
    (ha : answers C z Q) (hc : Inside Q (Certificate S g G b C)) :
    ∃ (t : ℕ) (Q' : Cols I M B), t ≤ N ∧ t ≤ b ∧
      (∀ y, Q'.wt y ≤ 2*((N:ℝ)+1) * Q.wt y) ∧
      Inside Q' (Source C T z G (Available Q S g b) t) := by
  have hh : 1/2 ≤ mass Q.wt (fun y =>
      ∃ t ≤ N, Source C T z G (Available Q S g b) t y) := by
    have hu : mass Q.wt (fun _ => True) = 1 := by simp [mass,Q.total]
    refine le_trans (show 1/2 ≤ mass Q.wt (fun _ => True) by rw [hu]; norm_num)
      (mass_subset Q.nn ?_)
    intro y hy _
    obtain ⟨D,U,hsub,hd,hf,hp,hg⟩ := hc y hy
    refine ⟨_,(card_le_univ (D \ T)).trans hn,D,U,⟨⟨hsub,⟨y,hf⟩,?_⟩,hp,
      fun u hu e he => hf _ hu e (mem_sdiff.mp he).1,hd,y,hy,hg⟩,rfl⟩
    exact fun u hu e he => (hf u hu _ (hsub he)).trans (ha y hy e he)
  obtain ⟨t,Q',ht,hd,hsrc⟩ := pick hh
  obtain ⟨y,hy⟩ := Q'.some_atom
  obtain ⟨D,U,hseed,he⟩ := hsrc _ hy
  exact ⟨t,Q',ht,he ▸ (card_le_card sdiff_subset).trans hseed.allow.1,hd,hsrc⟩

theorem Scale.switch (s : Scale (I × M) M B N k x ρ A G τ row col)
    (hk : 0 < k) (hq : ∀ l : ℕ, (l:ℝ) ≤ b/x^24 → l ≤ q) (hb : 2*b ≤ Bmax) :
    Switch I M B (row k) A (col k) G ρ b q Bmax := by
  intro C T z X Q S g hx ha hm hc
  have hx' := avoid_common hx
  obtain ⟨t,Q',hn,ht,hd,hsrc⟩ := switch_pick (T:=T ∪ C) s.nle S g ha hc
  have hbig := s.big
  have hxp : 0 < x := by linarith
  rcases lt_or_ge (t:ℝ) (x^96) with hsmall|hlarge
  · obtain ⟨y,hy⟩ := Q'.some_atom
    obtain ⟨D,U,hseed,he⟩ := hsrc _ hy
    obtain ⟨X',hst,hx'⟩ := s.small le_rfl hx' hseed.frozen hseed.pattern (by rwa [he])
    refine .done ⟨Nat.zero_le _,by simp [hx.card],C,D,X',U,Subset.rfl,Subset.rfl,
      fun _ _ => rfl,?_,hx'.support,hst,hseed.allow.2⟩
    have := hseed.allow.1
    omega
  cases k with
  | zero => omega
  | succ i =>
    obtain ⟨L,n,J,hs,hbud,hbill⟩ := s.plan i (by omega) t hlarge hn
    apply (hs.gain s.Nge s.nle (s.row1 _ (by omega)) (s.rowMon _ (by omega)) (s.rowM _ (by omega))
      hbud s.pos s.lt hx' hm hd hsrc Subset.rfl 0).bind
    rintro p w m ⟨hm,hp,hw,H,D,X',U,Y',hH,hsub,⟨hD,y,hy,hu⟩,hx₁,hy₁,hmask,hsl,hcost,hycost⟩
    have hbound := next_width s.Nge (s.Gpos.trans_le (s.colCost _ le_rfl).1)
      (s.Gpos.trans_le (s.colCost _ (by omega)).1) hbill hsl
    have hθ : (t:ℝ)/x^12 ≤ (x^12)^i := by
      rw [div_le_iff₀ (by positivity),← pow_succ]
      exact (Nat.cast_le.mpr hn).trans s.cover
    apply (s.restores (show i ≤ i+1 by omega) _ _ _ _ _ _ _ _ hsub hx₁ hy₁ hmask hbound hθ).bind
    rintro p' w' l ⟨hl',hp',hw',C'',T'',X'',Y'',ax,ay,hc',hsub',ht',hst,hx'',hy'',_⟩
    have ht'₁ : (t:ℝ) ≤ b := by exact_mod_cast ht
    refine .done ⟨hq l ?_,by rw [hx.card] at hp; omega,
      C'',T'',X'',Y'',subset_union_left.trans hc',hsub',
      fun u hu' => (hw _ hu').trans (hw' _ (by rw [dom,image_union]; exact mem_union_left _ hu')),
      ?_,fun u h => hcost.support _ (hx''.support _ h),hst,y,hy,?_⟩
    · simpa using query_charge hbig ht'₁ hbill.count hm hl'
    · have hhh := cell_charge hbig ht'₁ hbill.extra
        ((card_union_le _ _).trans (Nat.add_le_add_left hH _))
        (a:=0) (by simp; exact_mod_cast hD) ht'
      exact le_trans (by exact_mod_cast (by simpa using hhh : (T''.card:ℝ) ≤ 2*b)) hb
    exact fun u h => hu _ (hycost.support _ (hy''.support _ h))

end Comparison.Depth
