import FragReveal

/-! Matching and revealed-label invariants on a branch. -/
noncomputable section
namespace Frag
open Comparison Finset
open scoped Classical
variable {V B : Type} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
  {D W U T : Finset V} {M H : Finset (Finset V)} {u : ℕ}

def places (M : Finset (Finset V)) := M.biUnion id

omit [Fintype V] in
lemma in_places {E : Finset V} (he : E ∈ M) : E ⊆ places M :=
  fun _ h => mem_biUnion.mpr ⟨E,he,h⟩

omit [Fintype V] in
lemma places_card (hm : MatchingOff u T M) : (places M).card ≤ u * M.card := by
  unfold places
  rw [card_biUnion hm.disj]
  exact (sum_le_sum (g := fun _ => u) (fun E h => hm.size E h)).trans
    (by simp [mul_comm])

omit [Fintype V] in
lemma places_union (M H : Finset (Finset V)) : places (M ∪ H) = places M ∪ places H :=
  by
    ext i
    simp [places,or_and_right,exists_or]

omit [Fintype V] in
lemma match_grow (hm : MatchingOff u T M) (hh : MatchingOff u (T ∪ places M) H) :
    Disjoint H M ∧ MatchingOff u T (M ∪ H) := by
  have hd {E F : Finset V} (he : E ∈ H) (hf : F ∈ M) : Disjoint E F :=
    (hh.off _ he).mono_right ((in_places hf).trans subset_union_right)
  refine ⟨disjoint_left.mpr ?_, ?_,?_,?_,?_⟩
  · intro E he he'
    obtain ⟨v,hv⟩ := hh.ne _ he
    exact disjoint_left.mp (hd he he') hv hv
  · exact fun E h => (mem_union.mp h).elim (hm.ne E) (hh.ne E)
  · exact fun E h => (mem_union.mp h).elim (hm.size E) (hh.size E)
  · exact fun E h => (mem_union.mp h).elim (hm.off E)
      (fun he => (hh.off E he).mono_right subset_union_left)
  · intro E he F hf hne
    rcases mem_union.mp he with he|he <;> rcases mem_union.mp hf with hf|hf
    · exact hm.disj he hf hne
    · exact (hd hf he).symm
    · exact hd he hf
    · exact hh.disj he hf hne

namespace Task
variable {A : Task V B} {R Y : Finset (V → B)}

structure Path (A : Task V B) (R : Finset (V → B)) (D W : Finset V)
    (M : Finset (Finset V)) : Prop where
  ok : MatchingOff A.u A.T M
  dis : Disjoint D (places M)
  labels : ∀ y ∈ R, ∀ z ∈ R, ∀ i ∈ W, z i = y i
  skip : ∃ w, ∀ y ∈ R, Avoids M w y

omit [DecidableEq B] in
lemma Path.mono (h : A.Path R D W M) (hy : Y ⊆ R) : A.Path Y D W M := by
  obtain ⟨w,hw⟩ := h.skip
  exact ⟨h.ok,h.dis,fun y hi z hj => h.labels y (hy hi) z (hy hj),w,fun y hi => hw y (hy hi)⟩

omit [DecidableEq B] in
lemma Path.grow (h : A.Path R D W M) (hy : Y ⊆ R)
    (hh : MatchingOff A.u (A.T ∪ places M) H) (w : V → B)
    (hw : ∀ y ∈ Y, Avoids H w y) (hu : ∀ y ∈ Y, ∀ z ∈ Y, ∀ i ∈ U, z i = y i) :
    A.Path Y (D \ places H) (W ∪ U) (M ∪ H) := by
  refine ⟨(match_grow h.ok hh).2,?_,?_,?_⟩
  · rw [places_union]
    exact disjoint_left.mpr fun i hi hi' => (mem_union.mp hi').elim
      (disjoint_left.mp h.dis (mem_sdiff.mp hi).1) (mem_sdiff.mp hi).2
  · exact fun y hi z hj i hv => (mem_union.mp hv).elim
      (h.labels y (hy hi) z (hy hj) i) (hu y hi z hj i)
  · obtain ⟨v,hv⟩ := h.skip
    refine ⟨fun i => if i ∈ places M then v i else w i, ?_⟩
    intro y hi E he ha
    rcases mem_union.mp he with he|he
    · exact hv y (hy hi) E he (fun i hii => by
        simpa [in_places he hii] using ha i hii)
    · apply hw y hi E he
      intro i hii
      have hn : i ∉ places M := disjoint_left.mp ((hh.off _ he).mono_right subset_union_right) hii
      simpa [hn] using ha i hii

omit [DecidableEq B] in
lemma terminal (h : A.Path R D W M) (hp : 0 < mass A.P.wt (· ∈ R))
    (ht : (places M).card ≤ A.t) (hw : Weak A.u A.k A.a (given A.P (· ∈ R) hp) (A.T ∪ places M))
    (hu : U ⊆ D) : A.loss R (W ∪ U) ≤ 0 := by
  refine A.loss_zero hp _ ht hw ?_
  intro y hy z hz i hi
  obtain ⟨hm,hwu⟩ := mem_inter.mp hi
  exact h.labels y hy z hz i ((mem_union.mp hwu).resolve_right
    (fun hv => disjoint_left.mp h.dis (hu hv) hm))

def branch (R : Finset (V → B)) (H : Finset (Finset V)) (w : V → B) :=
  R.filter (Avoids H w)

omit [DecidableEq B] in
lemma violation (A : Task V B) (hp : 0 < mass A.P.wt (· ∈ R))
    (hb : ¬ Weak A.u A.k A.a (given A.P (· ∈ R) hp) (A.T ∪ places M)) :
    ∃ H, MatchingOff A.u (A.T ∪ places M) H ∧ A.k ≤ H.card ∧
      ∃ w, A.a^H.card * amount A.P R < amount A.P (branch R H w) := by
  unfold Weak at hb
  push_neg at hb
  obtain ⟨H,hh,hk,w,ha⟩ := hb
  refine ⟨H,hh,hk,w,?_⟩
  change _ < mass (restrict A.P.wt (· ∈ R)) _ at ha
  rw [restrict_mass,lt_div_iff₀ hp] at ha
  rw [amount_mass,amount_mass]
  simpa only [branch,mem_filter] using ha

end Task
end Frag
