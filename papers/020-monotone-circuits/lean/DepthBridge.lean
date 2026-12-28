import DepthTags
import FragPost
import FragAdaptive

/-! Restore the state predicate after making the fresh thinning and
partition. The selected supporting past can change with the answers. -/
noncomputable section
namespace Comparison.Depth
open Finset Frag
open scoped Classical
variable {V B X : Type} [Fintype V] [DecidableEq V] [Fintype B] [Fintype X]
    {p v t r b d ε a : ℝ} {Y : Law (V → B)} {π : Law X}
    {row : X → Finset V} {T : Finset V}
    {h : Cut r v t p} {s : Sample (Pair V (V → B))}
    {u k L l : ℕ} {ret : Finset V → Finset V → Prop}
    {g g' : Finset V → (V → B) → Prop}

def Step (l : ℕ) (g g' : Finset V → (V → B) → Prop) :=
  ∀ F y G, G.card ≤ l →
    (∀ w : V → B, (∀ i ∈ G ∩ F, w i = y i) →
      ∃ z, g G z ∧ ∀ i ∈ G, z i = w i) → g' F y

def WeakTest (V B : Type) [Fintype V] [DecidableEq V] [Fintype B]
    (u k : ℕ) (a ρ ε : ℝ) :=
  ∀ (T : Finset V) (Q : Law (V → B)), Weak u k a Q T →
    fail ρ (Shatter (fun y => 0 < Q.wt y) T) ≤ ε

theorem bridge {Q : Law (V → B)} {S U A W : Finset V} {y : V → B}
    (hoff : ∀ i, 0 < π.wt i → Disjoint (row i) T)
    (hlen : ∀ F, ret W F → F.card ≤ l)
    (hw : WeakTest V B u k a (Cut.test r v t p) ε)
    (hg : Step l g g') (hs : S.card ≤ l)
    (hfix : Fixed Q (S ∩ U) y) (hweak : Weak u k a Q (T ∪ S))
    (hactive : ∀ z, 0 < Q.wt z → ∀ G, ret W G → G ⊆ A → g G z)
    (hua : U ⊆ A) :
    Ready π row (Miss row ret) L g' h l ε (W,U,y) := by
  refine ⟨S,hs,le_trans (h.act_test ?_) (hw _ _ hweak)⟩
  intro E A' W' hsub hd hsh
  intro F _ hf i hi hok he
  obtain ⟨G,hG,hg'⟩ := not_not.mp hok
  have hGF : G ⊆ W' ∪ F := by
    intro j hj
    by_cases hj' : j ∈ W'
    · exact mem_union_left _ hj'
    · exact mem_union_right _ (he ▸ mem_sdiff.mpr ⟨hg' hj,hj'⟩)
  have hsub' : G ⊆ U ∩ E := hGF.trans ((union_subset (subset_union_right (s₁:=A') (s₂:=W'))
    (hf.trans subset_union_left)).trans hsub)
  apply hg F y G (hlen G hG)
  intro w hw'
  obtain ⟨z,hz,hval⟩ := hsh w
  refine ⟨z,hactive _ hz _ hG (hsub'.trans (inter_subset_left.trans hua)),?_⟩
  intro j hj
  obtain ⟨hjU,hjE⟩ := mem_inter.mp (hsub' hj)
  by_cases hjS : j ∈ S
  · have hjF := (mem_union.mp (hGF hj)).resolve_left (disjoint_right.mp hd hjS)
    exact (hfix z hz _ (mem_inter.mpr ⟨hjS,hjU⟩)).trans
      (hw' _ (mem_inter.mpr ⟨hj,hjF⟩)).symm
  exact hval _ (mem_sdiff.mpr ⟨hjE,fun hh => hjS ((mem_union.mp hh).resolve_left
    (disjoint_left.mp (hoff i hi) (hg' hj)))⟩)

lemma exchange_words {q : ℝ} (P : Law (V → B)) (D : Finset V → (V → B) → Prop) :
    Sample.law P (fun y => draw q (fun E => ind (D E) y)) =
      ∑ E, ber q E * mass P.wt (D E) := by
  change (∑ y, P.wt y * draw q (fun E => ind (D E) y)) = _
  simp only [draw,mass_ind,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem bridge_partition {q : ℝ} {Q : Law (V → B)} {A W : Finset V}
    (hoff : ∀ i, 0 < π.wt i → Disjoint (row i) T)
    (hlen : ∀ F, ret W F → F.card ≤ l)
    (hw : WeakTest V B u k a (Cut.test r v t p) ε)
    (hg : Step l g g')
    (hactive : ∀ z, 0 < Q.wt z → ∀ G, ret W G → G ⊆ A → g G z)
    (hq : 0 < q) (hq' : q ≤ 1) (hpart : Partitioned u k l a q ε Q T A) :
    Sample.law Q (fun y => draw q (fun E =>
      ind (Ready π row (Miss row ret) L g' h l ε) (W,A ∩ E,y))) ≥ 1-ε := by
  obtain ⟨keep,part,hp,hm⟩ := hpart
  rw [← exchange_words Q keep] at hm
  refine hm.trans (Sample.le _ fun y _ => draw_le hq.le hq' ?_)
  intro E
  have hh : keep E y → Ready π row (Miss row ret) L g' h l ε (W,A ∩ E,y) := by
    intro hy
    obtain ⟨S,hS,hs,hfix,hweak⟩ := (hp E).good _ hy
    rw [inter_comm A E]
    refine bridge hoff hlen hw hg hs hfix hweak ?_ inter_subset_right
    intro z hz
    exact hactive _ (restrict_pos (P:=part E y) Q.nn hz).1
  unfold ind
  split_ifs <;> norm_num; tauto


/-- The two inequalities from the adaptive partition estimate. -/
structure ThinCost (B : Type) [Fintype B] (u k l : ℕ) (ρ c q ε a : ℝ) : Prop where
  qpos : 0 < q
  qle : q ≤ 1
  apos : 0 < a
  kpos : 0 < k
  cost : ∃ f : ℝ, 0 ≤ f ∧ (∀ j : ℕ, k ≤ j →
      2*((1-q+q*(Fintype.card B:ℝ))^(u*j) * f^j) ≤ Real.sqrt (a^j)) ∧
    ∀ j : ℕ, k ≤ j → l < u*j →
      (2*c) * (1-(ρ/Fintype.card B)^u)^j ≤ (ε*f^j)^2

theorem Output.reseed [DecidableEq B] [Nonempty B] {q ρ b' v' : ℝ}
    (ho : Output Y v p b d s)
    (hv : 0 < v) (hv' : v ≤ 1) (hp : 0 < p) (hp' : p ≤ 1) (he : 0 < ε)
    (hd : 0 ≤ d) (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hm : Mask ρ Y T)
    (hoff : ∀ i, 0 < π.wt i → Disjoint (row i) T)
    (hlen : ∀ W F, ret W F → F.card ≤ l) (hactive : Active ret g s)
    (hg : Step l g g') (hb : d/ε ≤ b')
    (hc : ThinCost B u k l ρ b' q ε a) (hvq : v*q = r)
    (hw : WeakTest V B u k a (Cut.test r v' t p) ε)
    (hnext : Cut r v' t p) :
    ∃ s' : Sample (Node V (V → B)), Input Y (Sample.mask p hp.le hp') r b d s' ∧
      (∀ x, 0 < s'.wt x → Ready π row (Miss row ret) L g' hnext l ε x) ∧
      s.mass - 2*ε ≤ s'.mass := by
  let Q := Ready π row (Miss row ret) L g' hnext l ε
  have hh := ho.thinned hc.qpos hc.qle hv hp hp' Q
  rw [hvq] at hh
  refine ⟨_,hh,fun x hx => (Sample.keep_pos hx).2,
    ho.keep_thin hc.qpos hc.qle hv hv' hp hp' he Q ?_⟩
  intro m hcov hpos
  refine bridge_partition hoff (hlen m.2) hw hg ?_ hc.qpos hc.qle ?_
  · intro y hy
    exact hactive m y (by rw [after] at hy; dsimp only at hy; exact (div_pos_iff_of_pos_right hpos).mp hy)
  · obtain ⟨f,hf,hcost,hcut⟩ := hc.cost
    exact adaptivepartition hm hρ hρ'
      ((div_nonneg hd he.le).trans hb) (fun y =>
        (ho.after_bound hcov hpos he hd y).trans
          (mul_le_mul_of_nonneg_right hb (Y.nn _))) m.1
      hc.qpos hc.qle he.le hf hc.apos hc.kpos hcost hcut

end Comparison.Depth
