import GraphCount
import FragMixed
import UnionCap

/-! The first vertex sample meets a new common matching. A single law
on proposed matchings is chosen before looking at either vertex sample. -/
noncomputable section
namespace Comparison.Matching
open Finset Frag Frag.Mixed
open scoped Classical
variable {V E X : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype X]
  {G : Graph V E} {t k : ℕ} {D J : Finset V} {I : Finset E}
  {R r p q β : ℝ} {μ f : X → ℝ} {row : X → Finset E} {S : X → Prop}

def Covered (G : Graph V E) (C : Finset E) (J : Finset V) :=
  ∀ e ∈ C, ¬ Disjoint (G.ends e) J

def Proposal (G : Graph V E) (row : X → Finset E) (μ f : X → ℝ)
    (S : X → Prop) (P : Law X) (D J : Finset V) (R : ℝ) (k : ℕ) (W : Finset V) :=
  ∃ x H C, 0 < P.wt x ∧ Group μ row R H C ∧ C.card ≤ k ∧
    Covered G C (J ∪ (W \ D)) ∧ ∀ x', H x' →
      S x' ∧ f x' ≤ f x ∧ Disjoint (Frag.rest row C x') (interior G D)

theorem propose (P : Law X)
    (hmatch : ∀ x, DisjointEdges G (row x)) (hD : D.card ≤ t)
    (hI : Covered G I J) (havoid : ∀ x, 0 < P.wt x →
      Disjoint (Frag.rest row I x) (interior G D))
    (hP : Cap (4*r) P.wt (Frag.rest row I))
    (hgood : Inside P (fun x => S x ∧ ¬ exceptional row μ f S q R (t^2) k x))
    (hq : 0 < q) (hq' : q ≤ 1) (hqk : q*(8*r) ≤ 1)
    (hr : Rates k r (r/t) β (1/128)) (hb : (rounds k:ℝ)*β ≤ p) (hp : p ≤ 1) :
    fail p (Proposal G row μ f S P D J R k) ≤ 1/100 := by
  let B := interior G D
  have hB : B.card ≤ t^2 := (card_interior G D).trans (Nat.pow_le_pow_left hD _)
  let A (a : X × Finset E) :=
    Frag.Win μ row f S a.1 B R k (row a.1 ∪ (a.2 \ B))
  have hs : ∀ x, 0 < P.wt x → fail q (fun U => A (x,U)) ≤ 1/10 := by
    intro x hx
    obtain ⟨hl,hh⟩ := hgood x hx
    exact le_of_not_gt fun h => hh ⟨hl,B,hB,h⟩
  let M := P.pair (Law.product E hq.le hq')
  have ha := joint_cut P hq hq' A hs
  let L := M.cut (show 0 < mass M.wt A from lt_of_lt_of_le (by norm_num) ha)
  have lh (a : X × Finset E) (h : 0 < L.wt a) : 0 < P.wt a.1 ∧ A a := by
    obtain ⟨hm,hA⟩ := restrict_pos M.nn h
    exact ⟨pos_of_mul_pos_left hm (ber_nn hq.le hq' _),hA⟩
  have cho (a : X × Finset E) : ∃ (H : X → Prop) (C : Finset E), 0 < L.wt a →
      Group μ row R H C ∧ C.card ≤ k ∧ C ⊆ row a.1 ∪ (a.2 \ B) ∧
      ∀ x', H x' → S x' ∧ f x' ≤ f a.1 ∧ Disjoint (Frag.rest row C x') B := by
    by_cases h : 0 < L.wt a
    · obtain ⟨H,C,hc⟩ := (lh a h).2
      exact ⟨H,C,fun _ => hc⟩
    · exact ⟨fun _ => False,∅,fun hh => (h hh).elim⟩
  choose H C hC using cho
  let F a := (C a).filter fun e => Disjoint (G.ends e) J
  have hf (a) (h : 0 < L.wt a) : F a ⊆ Frag.rest row I a.1 ∪ (a.2 \ B) := by
    intro e he
    obtain ⟨he,hj⟩ := mem_filter.mp he
    have hne : e ∉ I := fun hi => hI e hi hj
    rcases mem_union.mp ((hC a h).2.2.1 he) with h|h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨h,hne⟩)
    · exact mem_union_right _ h
  have hcap : Cap r L.wt F := by
    have hr' := hr.rpos
    have hu := union_cap P hP hq hq'
    have hlt : r ≤ ((4*r)⁻¹ + q)⁻¹ * (1/2) := by
      rw [inv_mul_eq_div,le_div_iff₀ (by positivity),mul_add,← div_eq_mul_inv]
      have he : r/(4*r) = 1/4 := by field_simp; ring
      nlinarith
    have hd := cap_restrict hu (by positivity) (by norm_num : (0:ℝ)<1/2) (by norm_num) ha
    exact (cap_mono hd hr' hlt).shrink fun a h =>
      (hf a h).trans (union_subset_union (Subset.refl _) sdiff_subset)
  have hvalid (a) (h : 0 < L.wt a) : DisjointEdges G (F a) := by
    have hg := (hC a h).1
    obtain ⟨x,_,hx⟩ := mass_pos hg.pos
    have hi : F a ⊆ row x := (filter_subset _ _).trans (hg.common x hx)
    exact fun e he f hf => hmatch x e (hi he) f (hi hf)
  have hdis (a) (h : 0 < L.wt a) : Disjoint (F a) B :=
    Disjoint.mono_left (hf a h) (disjoint_union_left.mpr
      ⟨havoid _ (lh a h).1,sdiff_disjoint⟩)
  have family := trim_family hr.rpos hD hcap hvalid hdis
    (fun a h => (card_filter_le _ _).trans (hC a h).2.1)
  have hh := mixedhit family L.total hr hb hp
  rw [fail_mass] at hh ⊢
  have hp0 : 0 ≤ p := le_trans (mul_nonneg (Nat.cast_nonneg _) hr.ppos.le) hb
  refine le_trans (mass_subset (ber_nn hp0 hp) ?_) (hh.trans (by norm_num))
  intro W _ hnw hw
  obtain ⟨a,ha,hh⟩ := hw
  obtain ⟨hg,hk,_,h'⟩ := hC a ha
  refine hnw ⟨a.1,H a,C a,(lh a ha).1,hg,hk,?_,h'⟩
  intro e he hd
  have hj : e ∈ F a := mem_filter.mpr ⟨he,hd.mono_right subset_union_left⟩
  apply hh _ (mem_image_of_mem _ hj)
  refine disjoint_left.mpr fun v hv hW => ?_
  obtain ⟨hv,hn⟩ := mem_sdiff.mp hv
  exact disjoint_left.mp hd hv (mem_union_right _ (mem_sdiff.mpr ⟨hW,hn⟩))

end Comparison.Matching
