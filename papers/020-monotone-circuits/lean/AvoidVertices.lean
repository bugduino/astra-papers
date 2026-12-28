import SelectResidual
import Proposals

/-! Avoid the new set of fixed non-one vertices. Sample on all vertices,
including old non-ones. Only endpoints outside the old forbidden set can
be assigned a forbidden edge. -/
noncomputable section
namespace Comparison.Matching
open Finset Frag Edges
open scoped Classical
variable {V E X : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype X]
  {G : Graph V E} {t : ℕ} {D : Finset V} {q p A R : ℝ} {μ : X → ℝ} {row : X → Finset E}

def NewForbidden (G : Graph V E) (D : Finset V) (N : Finset V → Finset V) (W : Finset V) :=
  interior G (N W) \ interior G D

omit [Fintype V] in
theorem orient (G : Graph V E) (D : Finset V) (N : Finset V → Finset V)
    (ht : ∀ W, (N W).card ≤ t) (hd : ∀ W, Disjoint (N W) (W \ D)) :
    ∃ assign : E → V,
      (∀ W e, e ∈ NewForbidden G D N W → assign e ∉ W) ∧
      ∀ W v, (NewForbidden G D N W ∩ block assign v).card ≤ t := by
  have hh (e) : ∃ v ∈ G.ends e, e ∉ interior G D → v ∉ D := by
    by_cases h : G.ends e ⊆ D
    · obtain ⟨v,hv⟩ := card_pos.mp (by rw [G.pair]; decide : 0 < (G.ends e).card)
      exact ⟨v,hv,fun hn => (hn (mem_filter.mpr ⟨mem_univ _,h⟩)).elim⟩
    · obtain ⟨v,hv,hne⟩ := not_subset.mp h
      exact ⟨v,hv,fun _ => hne⟩
  choose a ha using hh
  refine ⟨a,?_,?_⟩
  · intro W e he hw
    obtain ⟨hi,hj⟩ := mem_sdiff.mp he
    exact disjoint_left.mp (hd W) ((mem_filter.mp hi).2 (ha e).1)
      (mem_sdiff.mpr ⟨hw,(ha e).2 hj⟩)
  · intro W v
    refine le_trans (assigned_count G _ v (N W) ?_) (ht W)
    intro e he
    obtain ⟨hf,hv⟩ := mem_inter.mp he
    obtain ⟨w,hw,_,hew⟩ := partner G e (a e) (ha e).1
    exact ⟨w,(mem_filter.mp (mem_sdiff.mp hf).1).2 hw,by rw [← (mem_filter.mp hv).2]; exact hew⟩

theorem avoid_vertices {m : ℕ} (hm : Fintype.card E ≤ m)
    (P : Finset V → Prop) (N : Finset V → Finset V)
    (ht : ∀ W, (N W).card ≤ t) (hd : ∀ W, Disjoint (N W) (W \ D))
    (hP : 1/10 ≤ mass (ber p) P)
    (hc : Cap R μ row) (h1 : ∑ x, μ x = 1)
    (ha : ∀ x, 0 < μ x → Disjoint (row x) (interior G D))
    (hp : 0 < p) (hp' : p ≤ 1/2) (hq : 0 < q) (hq' : q < 1)
    (hR : 0 < R) (hA : 0 < A) (hqt : q*t ≤ p) (hqa : 25*q*A ≤ p)
    (hqr : (rounds m : ℝ)*2^24 ≤ q*R) :
    ∃ W, P W ∧ ∃ P' : Law X, Cap A P'.wt row ∧
      Inside P' (fun y => 0 < μ y ∧ Disjoint (row y) (interior G (N W))) := by
  obtain ⟨a,hf,hs⟩ := orient G D N ht hd
  let L := Law.product V hp.le (by linarith : p ≤ 1)
  have he : push L.wt id = ber p := by
    funext W
    simp [push,L,Law.product]
  obtain ⟨K,hK,hm'⟩ := edge_couple a hp hp' hq hq' hqt L.nn he hf hs
  obtain ⟨W,_,hh,Q,hQ,hq⟩ := select_residual L hK hm' P hP hc h1
    (fun y _ => (card_le_univ _).trans hm) hR hp hq hq'.le hA hqa hqr
  refine ⟨W,hh,Q,hQ,fun y hy => ?_⟩
  obtain ⟨hν,hn⟩ := hq y hy
  exact ⟨hν,disjoint_left.mpr fun e he hi => disjoint_left.mp hn he
    (mem_sdiff.mpr ⟨hi,disjoint_left.mp (ha y hν) he⟩)⟩

end Comparison.Matching
