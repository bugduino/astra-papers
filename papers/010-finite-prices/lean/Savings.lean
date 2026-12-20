import LexBoth

namespace Astra.Finite.Interval
noncomputable section
open Classical Finset Submodule Module
variable {I X : Type} [Fintype I] {S T : Set X} {K : Space I}
  {l b t : Tape I X} {k ell g R h : ℕ}

/-- At most one block can have been charged in advance. -/
def Credit (K : Space I) (ell g : ℕ) (S : Set X) (l : Tape I X) (k : ℕ) :=
  ∃ (b t : Tape I X) (U : Space I), l = b ++ t ∧ U ≤ K ∧ Safe S U b ∧ count S b ≤ g ∧
    count S t + ell * finrank ℝ U ≤ k

omit [Fintype I] in
lemma Credit.initial (K : Space I) (ell : ℕ) (S : Set X) (l : Tape I X)
    (le : count S l ≤ k) : Credit K ell g S l k :=
  ⟨[],l,⊥,rfl,bot_le,by simp [Safe],by simp [count],by simpa using le⟩

omit [Fintype I] in
lemma Credit.mono (a : Credit K ell g S l k) (s : T ⊆ S) : Credit K ell g T l k := by
  obtain ⟨b,t,U,rfl,u,v,cb,w⟩ := a
  exact ⟨b,t,U,rfl,u,v.restrict s,(count_mono s _).trans cb,(Nat.add_le_add_right (count_mono s _) _).trans w⟩

def Pays (K : Space I) (ell g k : ℕ) (S : Set X) (l : Tape I X) (i : I) :=
  ∀ T : Set X, T ⊆ S → Safe T (flatAt i) l → ∃ j, j+ell ≤ k ∧ Credit K ell g T l j

lemma read_direction (far : Apart K h) {U : Space I} (le : U ≤ K) (ne : U ≠ ⊥)
    (safe : Safe S U b) (cb : count S b ≤ g) (budget : count S t + ell * finrank ℝ U ≤ k) :
    h ≤ (univ.filter (Pays K ell g k S (b++t))).card := by
  obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  refine (far v (le hv) nv).trans (card_le_card ?_)
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,fun T sub st => ?_⟩
  let W : Space I := U ⊓ flatAt i
  have sm : W < U := by
    refine lt_of_le_of_ne inf_le_left fun e => (mem_filter.mp hi).2 ?_
    have hw : v ∈ W := e.symm ▸ hv
    exact hw.2
  have dec : finrank ℝ W + 1 ≤ finrank ℝ U := finrank_lt_finrank_of_lt sm
  refine ⟨count T t+ell*finrank ℝ W,?_,b,t,W,rfl,
    le_trans inf_le_left le,?_,(count_mono sub _).trans cb,le_rfl⟩
  · rw [add_assoc,← Nat.mul_succ]
    exact (Nat.add_le_add (count_mono sub t) (Nat.mul_le_mul_left ell dec)).trans budget
  · exact fun a ha x hx y hy => ⟨safe _ ha _ (sub hx) _ (sub hy),st.part _ ha x hx y hy⟩

lemma step_full (ord : Ordered l) (safe : Safe S K l)
    (far : Apart K h) (rob : Robust K g ell R h) (cost : ell * R ≤ g)
    (large : g ≤ count S l) (hn : 0 < g) (cap : count S l ≤ k) :
    h ≤ (univ.filter (Pays K ell g k S l)).card := by
  obtain ⟨b,t,rfl,hb⟩ := prefix_at large
  rw [count_append,hb] at cap
  let cheap (i : I) := ∃ T : Set X, T ⊆ S ∧ Safe T (flatAt i) b ∧
    count S b < count T b + ell ∧ T.Nonempty
  have nonempty : S.Nonempty := by
    by_contra e
    have hz : Safe S ⊥ b := fun _ _ x hx => (e ⟨x,hx⟩).elim
    have := hz.no_live
    omega
  by_cases many : h ≤ (univ.filter fun i => ¬ cheap i).card
  · have hg : ell ≤ g := by
      by_cases hr : 0 < R
      · exact (Nat.le_mul_of_pos_right _ hr).trans cost
      · have ho := rob [] (by simp) (by simp)
        omega
    refine many.trans (card_le_card ?_)
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,fun T sub st => ?_⟩
    refine ⟨count T (b++t),?_,Credit.initial _ _ _ _ le_rfl⟩
    rw [count_append]
    by_cases ne : T.Nonempty
    · have hp : count T b+ell ≤ count S b :=
        le_of_not_gt fun e => (mem_filter.mp hi).2 ⟨T,sub,st.part,e,ne⟩
      have := count_mono sub t
      omega
    · have hz : Safe T ⊥ b := fun _ _ x hx => (ne ⟨x,hx⟩).elim
      have := hz.no_live
      have := count_mono sub t
      omega
  · have pick (i : I) : ∃ x ∈ S, cheap i →
        ∃ T : Set X, T ⊆ S ∧ Safe T (flatAt i) b ∧
          count S b < count T b + ell ∧ x ∈ T := by
      by_cases c : cheap i
      · obtain ⟨T,s,v,p,x,hx⟩ := c
        exact ⟨x,s hx,fun _ => ⟨_,s,v,p,hx⟩⟩
      · obtain ⟨x,hx⟩ := nonempty
        exact ⟨x,hx,fun a => (c a).elim⟩
    choose q hq hq' using pick
    let W := (K ⊓ span ℝ {v | v ∈ picked S q b} : Space I)
    have small : finrank ℝ W < R := by
      apply rob (picked S q b) (by rw [picked_length,hb])
      refine le_trans (card_le_card ?_) (le_of_not_ge many)
      intro i hi
      refine mem_filter.mpr ⟨mem_univ _,fun c => ?_⟩
      obtain ⟨T,sub,st,he,hx⟩ := hq' i c
      have col := columns sub hx ord.cut st
      have := (mem_filter.mp hi).2
      omega
    have ok : Safe S W b := row_space ord.cut safe.part hq
    have ne : W ≠ ⊥ := by
      intro hw
      rw [hw] at ok
      have := ok.no_live
      omega
    exact read_direction (U:=W) far inf_le_left ne ok hb.le (by
      have := (Nat.mul_le_mul_left ell small.le).trans cost
      omega)

theorem progress (ord : Ordered l) (safe : Safe S K l)
    (far : Apart K h) (rob : Robust K g ell R h) (cost : ell * R ≤ g)
    (large : g ≤ count S l) (hn : 0 < g) (credit : Credit K ell g S l k) :
    h ≤ (univ.filter (Pays K ell g k S l)).card := by
  obtain ⟨b,t,U,rfl,le,sb,cb,c⟩ := credit
  by_cases he : U = ⊥
  · subst U
    exact step_full ord safe far rob cost large hn (by rw [count_append,sb.no_live]; omega)
  exact read_direction far le he sb cb c



lemma delay (credit : Credit K ell g S l k) : count S l ≤ k+g := by
  obtain ⟨b,t,U,rfl,_,_,a,c⟩ := credit
  rw [count_append]; omega

#print axioms progress
end
end Astra.Finite.Interval
