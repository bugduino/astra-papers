import DepthStart

/-! The first descent may use an available law other than the masked
word law. Only the labels on the newly fixed part must coincide. -/
noncomputable section
namespace Comparison.Depth
open Finset Frag Real
open scoped Classical
variable {I M B : Type} [Fintype I] [Fintype M] [DecidableEq I] [DecidableEq M]
    [Nonempty M] [Fintype B] [Nonempty B] [DecidableEq B]
    {C T D F E : Finset (I × M)} {z w : I → B}
    {X : Rows I M} {Y Q : Cols I M B}
    {R A G ρ : ℝ} {N t₀ L n J : ℕ}

omit [Nonempty M] [Nonempty B] [DecidableEq B] in
lemma pattern_density {d : ℝ} (h : Pattern G Y D)
    (hd : 0 ≤ d) (hu : ∀ y, Q.wt y ≤ d * Y.wt y) :
    PatternSlack G Q (D ∪ F) d := by
  intro E he a
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (h _ (disjoint_union_right.mp he).1 a) hd)
  rw [mass,mass,mul_sum]
  refine sum_le_sum fun y _ => ?_
  split <;> first | exact hu _ | simp

omit [Nonempty M] [DecidableEq B] in
lemma patch {y : I × M → B}
    (hN : 2 ≤ N) (hf : F.card ≤ J) (hsub : F ⊆ E) (hoff : Disjoint F T)
    (hpost : Post N ρ Y D E) (hy : Frozen C D z Y) (hp : Pattern G Y D)
    (hs : Fixed Y (D \ T) y) (hw : Agrees (dom C) z w)
    (hval : ∀ e ∈ F, e ∈ D → y e = w e.1) :
    ∃ Q : Cols I M B, Frozen (C ∪ F) (D ∪ F) w Q ∧
      Mask ρ Q (D ∪ F) ∧ PatternSlack G Q (D ∪ F) ((N:ℝ)^(6*(J+1))) ∧
      Cost Y Q D.card (D ∪ F).card (6 * (J+1:ℝ) * log N) := by
  obtain ⟨Q,hfixed,hd,hm⟩ :=
    hpost (F \ D) (sdiff_subset.trans hsub) sdiff_disjoint (fun e => w e.1)
  have he : D ∪ (F \ D) = D ∪ F := by ext; simp
  rw [he] at hm
  have hd' (u) : Q.wt u ≤ (N:ℝ)^(6*(J+1)) * Y.wt u :=
    (hd u).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ N by omega)) (by
        have := (card_le_card (sdiff_subset : F \ D ⊆ F)).trans hf
        omega)) (Y.nn _))
  have hc : Cost Y Q D.card (D ∪ F).card (6 * (J+1:ℝ) * log N) := by
    apply cost_of_density _ (card_le_card subset_union_left)
    intro u
    rw [show (6:ℝ) * (J+1:ℝ) = ((6*(J+1):ℕ):ℝ) by push_cast; rfl,
      exp_nat_mul,exp_log (by positivity)]
    exact hd' _
  refine ⟨Q,(hy.subLaw hc.support).more hw ?_,hm,pattern_density hp (by positivity) hd',hc⟩
  intro u hu e hfe
  by_cases h : e ∈ D
  · exact (hs u (hc.support _ hu) e (mem_sdiff.mpr ⟨h,disjoint_left.mp hoff hfe⟩)).trans
      (hval e hfe h)
  exact hfixed u hu e (mem_sdiff.mpr ⟨hfe,h⟩)


abbrev Permit (I M B : Type) [Fintype I] [Fintype M] [DecidableEq I] [DecidableEq M]
    [Fintype B] := Finset (I × M) → Cols I M B → Prop

structure Seed (C T : Finset (I × M)) (z : I → B) (G : ℝ)
    (ok : Permit I M B) (y : I × M → B) (D : Finset (I × M)) (Y : Cols I M B) : Prop where
  frozen : Frozen C D z Y
  pattern : Pattern G Y D
  fixed : Fixed Y (D \ T) y
  allow : ok D Y

def Source (C T : Finset (I × M)) (z : I → B) (G : ℝ) (ok : Permit I M B)
    (t₀ : ℕ) (y : I × M → B) :=
  ∃ D Y, Seed C T z G ok y D Y ∧ (D \ T).card = t₀

def Gain (C : Finset (I × M)) (z : I → B) (X : Rows I M) (ok : Permit I M B)
    (A G ρ : ℝ) (N L J n : ℕ) (p : Finset I) (j : ℕ)
    (q : Finset I) (w : I → B) (m : ℕ) :=
  m ≤ j + n + J ∧ q.card + j ≤ p.card + m ∧ Agrees (dom C) z w ∧
  ∃ (H D : Finset (I × M)) (X' : Rows I M) (Y Q : Cols I M B),
    H.card ≤ J ∧ dom (C ∪ H) ⊆ q ∧ ok D Y ∧
    RowState A (C ∪ H) (D ∪ H) X' ∧ Frozen (C ∪ H) (D ∪ H) w Q ∧
    Mask ρ Q (D ∪ H) ∧ PatternSlack G Q (D ∪ H) ((N:ℝ)^(6*(J+1))) ∧
    Cost X X' C.card (C ∪ H).card (-log (cut N (100*L))) ∧
    Cost Y Q D.card (D ∪ H).card (6 * (J+1:ℝ) * log N)

variable {j : ℕ} {p : Finset I} {ok : Permit I M B}
    {y : I × M → B} {S : (I × M → B) → Finset (I × M)}

omit [DecidableEq B] in
theorem Seed.transfer (hy : Seed C T z G ok y D Y)
    (hx : RowState R C T X) (hN : 2 ≤ N)
    (hA : 1 ≤ A) (ha : A ≤ R) (ham : A ≤ Fintype.card M)
    (hb : Budget R A (cut N (100*L)) J)
    (hp : dom C ⊆ p) (hS : S y = D \ T) (j n : ℕ)
    {A' W : Finset (I × M)} (hsub : A' ∪ W ⊆ E)
    (hw : Disjoint W (S y)) (hpost : Post N ρ Y D E) :
    Transfer X (free C) (fun u => denied X (free C) A N L (S u)) L
      (Call (Gain C z X ok A G ρ N L J n p j) p z j n 0) (y,univ,y) (A',W) := by
  intro F hF hf i hi hok he
  change free C i \ W = F at he
  have hoff : free C i \ F ⊆ W := by
    intro e hh
    by_contra he'
    exact (mem_sdiff.mp hh).2 (he ▸ mem_sdiff.mpr ⟨(mem_sdiff.mp hh).1,he'⟩)
  have hearn : allocated X (free C) A N L (S y) F i := by
    by_contra h
    exact hok ⟨F,hF,⟨he ▸ sdiff_subset,Disjoint.mono_left hoff hw⟩,h⟩
  obtain ⟨H,X',_,hh,hj,hrow,hcost⟩ := hx.select hN hA ha ham hb hearn
  have ho : Disjoint H T := Disjoint.mono_left hh (hx.off _ hi)
  have hH : H ⊆ E := by
    intro e he'
    apply hsub
    by_cases hw' : e ∈ W
    · exact mem_union_right _ hw'
    exact mem_union_left _ (hf (he ▸ mem_sdiff.mpr ⟨hh he',hw'⟩))
  have hrow' : RowState A (C ∪ H) (D ∪ H) X' := by
    refine ⟨hrow.common,?_,hrow.cap⟩
    intro x hxx
    obtain ⟨hs,hd⟩ := disjoint_union_right.mp (hrow.off x hxx)
    rw [hS] at hs
    rw [disjoint_union_right]
    refine ⟨disjoint_left.mpr ?_,hd⟩
    intro e he' hd'
    have hsub' : free (C ∪ H) x ⊆ free C x :=
      sdiff_subset_sdiff (Subset.refl _) subset_union_left
    exact disjoint_left.mp hs he' (mem_sdiff.mpr ⟨hd',
      disjoint_left.mp (hx.off x (hcost.support _ hxx)) (hsub' he')⟩)
  intro q w l hpq hz hl hq hfq hyf
  apply Route.batch (dom H)
  intro w' hw'
  have hz' : Agrees (dom C) z w' := fun i he =>
    (hz _ (hp he)).trans (hw' _ (hpq (hp he)))
  obtain ⟨Q,hfrozen,hm,hpat,hc⟩ :=
    patch hN hj hH ho hpost hy.frozen hy.pattern hy.fixed hz' (by
      intro e he' hd
      have hse := hS.symm ▸ (mem_sdiff.mpr ⟨hd,disjoint_left.mp ho he'⟩ : e ∈ D \ T)
      have hfe : e ∈ F := he ▸ mem_sdiff.mpr ⟨hh he',disjoint_right.mp hw hse⟩
      exact (hyf e hfe).trans (hw' _ (hfq (mem_image_of_mem Prod.fst hfe))))
  refine .done ⟨by have := (show (dom H).card ≤ J from card_image_le.trans hj); omega,
    by have := card_union_le q (dom H); omega,
    hz',H,D,X',Y,Q,hj,?_,hy.allow,hrow',hfrozen,hm,hpat,hcost,hc⟩
  rw [dom,image_union]
  exact union_subset_union (hp.trans hpq) (Subset.refl _)


theorem Schedule.gain (hs : Schedule (I × M) B N R ρ G t₀ L n)
    (hN : 2 ≤ N) (hn : Fintype.card (I × M) ≤ N)
    (hA : 1 ≤ A) (ha : A ≤ R) (ham : A ≤ Fintype.card M)
    (hb : Budget R A (cut N (100*L)) J)
    (hr : 0 < ρ) (hr' : ρ < 1)
    (hx : RowState R C T X) (hm : Mask ρ Y T)
    (hQ : ∀ y, Q.wt y ≤ 2*((N:ℝ)+1) * Y.wt y)
    (hseed : Inside Q (Source C T z G ok t₀)) (hp : dom C ⊆ p) (j : ℕ) :
    Route (Gain C z X ok A G ρ N L J n p j) p z j := by
  have he : ∀ y, ∃ D U, 0 < Q.wt y →
      Seed C T z G ok y D U ∧ (D \ T).card = t₀ := by
    intro y
    by_cases h : 0 < Q.wt y
    · obtain ⟨D,U,h₁,h₂⟩ := hseed y h
      exact ⟨D,U,fun _ => ⟨h₁,h₂⟩⟩
    exact ⟨∅,Q,fun hy => False.elim (h hy)⟩
  choose D U hD using he
  let S := fun y => D y \ T
  have hR := zero_lt_one.trans_le (hA.trans ha)
  apply finish_call (M := M) (n:=n)
  refine hs.solve hN hn hR hx.cap hx.off hr hr' hm hQ _
    (call_step _ _ _ _ _) hA S (fun y hy => (hD y hy).2.le) ?_
  intro y hy
  have hs' := (hD y hy).1
  exact ⟨_,_,hs'.pattern,fun _ _ _ => hs'.transfer hx hN hA ha ham hb hp rfl j n⟩

end Comparison.Depth
