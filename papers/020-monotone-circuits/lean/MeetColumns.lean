import AvoidVertices
import Columns

/-! Synchronizing independent vertex samples. The row group is chosen
after the first sample, before conditioning on success of the column. -/
noncomputable section
namespace Comparison.Matching
open Finset Frag
open scoped Classical
variable {V E X B : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype X]
  [Fintype B] [DecidableEq B] {G : Graph V E} {t k : ℕ} {D J : Finset V}
  {p q R A z : ℝ} {μ f : X → ℝ} {row : X → Finset E} {S : X → Prop}

def Labels (o : B) (D J W : Finset V) (y : V → B) :=
  J ∪ (W \ D) ⊆ Hits o y

def Admits (Q : Law (V → B)) (o : B) (D J : Finset V) (p : ℝ) :=
  ∀ U, 1/2 ≤ mass Q.wt U →
    1/5 ≤ ∑ W : Finset V, ber p W * mass (ber p)
      (fun Z => ∃ y, 0 < Q.wt y ∧ U y ∧ Labels o D J (W ∪ Z) y)

theorem synchronize (h : Finset V → Prop) (g : Finset V → Finset V → Prop)
    (hp : 0 < p) (hp' : p ≤ 1) (hh : fail p h ≤ 1/100)
    (hg : 1/5 ≤ ∑ W, ber p W * mass (ber p) (g W)) :
    ∃ W, h W ∧ 1/10 ≤ mass (ber p) (g W) := by
  by_contra hn
  have he : (∑ W, ber p W * mass (ber p) (g W)) ≤
      (∑ W : Finset V, ber p W) * (1/10) + fail p h := by
    unfold fail
    rw [sum_mul,← sum_add_distrib]
    refine sum_le_sum fun W _ => ?_
    have hw := ber_nn hp.le hp' W
    by_cases hw' : h W
    · have hlt : mass (ber p) (g W) < 1/10 := lt_of_not_ge (fun h => hn ⟨W,hw',h⟩)
      rw [if_pos hw',add_zero]
      exact mul_le_mul_of_nonneg_left hlt.le hw
    · rw [if_neg hw']
      have hu := (mass_le (ber_nn hp.le hp') (g W)).trans_eq (ber_sum p V)
      exact (mul_le_of_le_one_right hw hu).trans (le_add_of_nonneg_left (by positivity))
  rw [ber_sum] at he
  linarith

def Reached (G : Graph V E) (row : X → Finset E) (S : X → Prop)
    (Y : (V → B) → Prop) (o : B) (f : X → ℝ) (g : (V → B) → ℝ)
    (p A : ℝ) (t k : ℕ) :=
  ∃ (P : Law X) (Q : Law (V → B)) (C : Finset E) (D J : Finset V),
    Inside P S ∧ Inside Q Y ∧ Box P Q f g ∧
    C.card ≤ k ∧ D.card ≤ t ∧ Covered G C J ∧
    Cap A P.wt (Frag.rest row C) ∧
    Inside P (fun x => Disjoint (Frag.rest row C x) (interior G D)) ∧
    Inside Q (fun y => J ⊆ Hits o y) ∧ Admits Q o D J p

/-- Only the column sampling consequence of the sparse coupling is
needed. The fixed labels split into non-ones D and ones J. -/
def ColumnInput (V B : Type) [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
    (o : B) (p z : ℝ) :=
  ∀ (T : Finset V) (y : V → B) (Q : Law (V → B)), Fixed Q T y → Pattern z Q T →
    Admits Q o (T \ Hits o y) (T ∩ Hits o y) p

omit [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] in
lemma mono_covered {C : Finset E} {D J : Finset V} (h : Covered G C D)
    (hs : D ⊆ J) : Covered G C J := fun _ he hd => h _ he (hd.mono_right hs)

lemma fixed_one {T : Finset V} {y : V → B} {Q : Law (V → B)} (o : B)
    (h : Fixed Q T y) : Inside Q (fun y' => T ∩ Hits o y ⊆ Hits o y') := by
  intro w hw v hv
  obtain ⟨ht,hh⟩ := mem_inter.mp hv
  exact mem_filter.mpr ⟨mem_univ _,(h w hw v ht).trans (mem_filter.mp hh).2⟩

theorem restore {m : ℕ} (hm : Fintype.card E ≤ m) (hμ : ∀ i, 0 ≤ μ i)
    (P : Law X) (Q : Law (V → B)) (g : (V → B) → ℝ) (o : B)
    (Y U : (V → B) → Prop)
    (hp : 0 < p) (hp' : p ≤ 1/2) (hq : 0 < q) (hq' : q < 1)
    (hR : 0 < R) (hA : 0 < A) (hqt : q*t ≤ p) (hqa : 25*q*A ≤ p)
    (hqr : (rounds m : ℝ)*2^24 ≤ q*R)
    (cs : ColumnInput V B o p z) (hu : 1/2 ≤ mass Q.wt U)
    (ha : Admits Q o D J p)
    (cert : ∀ y, 0 < Q.wt y → U y → ∀ T : Finset V, T.card ≤ 2*k →
      Certificate Y g z t T y)
    (hbox : ∀ x y, 0 < P.wt x → 0 < Q.wt y → U y → f x ≤ g y)
    (prop : fail p (Proposal G row μ f S P D J R k) ≤ 1/100) :
    Reached G row S Y o f g p A t k := by
  let L (W Z : Finset V) := ∃ y, 0 < Q.wt y ∧ U y ∧ Labels o D J (W ∪ Z) y
  obtain ⟨W,hw,hl⟩ := synchronize _ L hp (by linarith) prop (ha U hu)
  obtain ⟨x,H,C,hx,hg,hc,cover,hH⟩ := hw
  have hc' := (card_vertices G C).trans (Nat.mul_le_mul_left 2 hc)
  obtain ⟨y₀,_⟩ := Q.some_atom
  have get (Z : Finset V) : ∃ (y : V → B) (T : Finset V) (Q' : Law (V → B)),
      L W Z → 0 < Q.wt y ∧ U y ∧ Labels o D J (W ∪ Z) y ∧
        vertices G C ⊆ T ∧ T.card ≤ t ∧ Fixed Q' T y ∧ Pattern z Q' T ∧
          Inside Q' (fun y' => Y y' ∧ g y ≤ g y') := by
    by_cases hz : L W Z
    · obtain ⟨y,hy,hu',hy'⟩ := hz
      obtain ⟨T,Q',hT⟩ := cert y hy hu' _ hc'
      exact ⟨y,T,Q',fun _ => ⟨hy,hu',hy',hT⟩⟩
    · exact ⟨y₀,∅,Q,fun h => (hz h).elim⟩
  choose y T Q' get' using get
  let N (Z : Finset V) := if L W Z then T Z \ Hits o (y Z) else ∅
  have ht (Z) : (N Z).card ≤ t := by
    unfold N
    split
    · next hz => exact (card_le_card sdiff_subset).trans (get' Z hz).2.2.2.2.1
    · simp
  have hd (Z) : Disjoint (N Z) (Z \ D) := by
    unfold N
    split
    · next hz =>
      refine disjoint_left.mpr fun v hv hv' => (mem_sdiff.mp hv).2 ?_
      apply (get' Z hz).2.2.1
      obtain ⟨hZ,hD⟩ := mem_sdiff.mp hv'
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_union_right _ hZ,hD⟩)
    · simp
  obtain ⟨Z,hZ,P',hP',hs⟩ := avoid_vertices hm _ N ht hd hl hg.cap (restrict_sum hg.pos)
    (fun x hx => (hH _ (restrict_pos hμ hx).2).2.2) hp hp' hq hq' hR hA hqt hqa hqr
  obtain ⟨hy,hyU,hyL,hv,ht',hfixed,hpat,hscore⟩ := get' Z hZ
  let J' := T Z ∩ Hits o (y Z)
  have hcov : Covered G C J' := by
    intro e he hd
    apply cover e he
    apply disjoint_left.mpr
    intro v hve hJ
    refine disjoint_left.mp hd hve (mem_inter.mpr ⟨hv (mem_biUnion.mpr ⟨e,he,hve⟩),hyL ?_⟩)
    rcases mem_union.mp hJ with h|h
    · exact mem_union_left _ h
    · obtain ⟨hW,hD⟩ := mem_sdiff.mp h
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_union_left _ hW,hD⟩)
  have hrow (x') (h : 0 < P'.wt x') := hH _ (restrict_pos hμ (hs x' h).1).2
  refine ⟨P',Q' Z,C,N Z,J',fun i hi => (hrow i hi).1,
    fun j hj => (hscore j hj).1,?_,hc,ht Z,hcov,hP',fun i hi => (hs i hi).2,
    fixed_one o hfixed,?_⟩
  · intro i j hi hj
    exact ((hrow i hi).2.1.trans (hbox x _ hx hy hyU)).trans (hscore j hj).2
  · dsimp only [N]
    rw [if_pos hZ]
    exact cs _ _ _ hfixed hpat

end Comparison.Matching
