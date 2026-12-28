import FragMatching

/-! The minimum discarded mass in an adaptive partition. This finite
optimization is just a convenient way of gluing disjoint branches. -/
noncomputable section
namespace Frag
open Comparison Finset
open scoped Classical
variable {V B : Type} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
  {a : ℝ} {P : Law (V → B)} {T U : Finset V} {u k t : ℕ}

def amount {X : Type} [Fintype X] (P : Law X) (R : Finset X) := ∑ x ∈ R, P.wt x

lemma amount_nn {X : Type} [Fintype X] (P : Law X) (R : Finset X) : 0 ≤ amount P R :=
  sum_nonneg fun x _ => P.nn x

lemma amount_mass {X : Type} [Fintype X] (P : Law X) (R : Finset X) :
    amount P R = mass P.wt (· ∈ R) := by
  classical
  have he : univ.filter (fun x => x ∈ R) = R := by ext; simp
  unfold amount mass
  conv_lhs => rw [← he,sum_filter]
  exact sum_congr rfl fun x _ => by by_cases h : x ∈ R <;> simp [h]

lemma amount_le {X : Type} [Fintype X] (P : Law X) {R S : Finset X} (h : R ⊆ S) :
    amount P R ≤ amount P S :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => P.nn _)

structure Task (V B : Type) [Fintype V] [DecidableEq V] [Fintype B] where
  P : Law (V → B)
  T : Finset V
  u : ℕ
  k : ℕ
  t : ℕ
  a : ℝ

namespace Task
variable (A : Task V B) {R S : Finset (V → B)}

def feasible (R : Finset (V → B)) (U : Finset V) (G : Finset (V → B)) :=
  G ⊆ R ∧ ∃ part, Partition A.u A.k A.t A.a A.P A.T U (· ∈ G) part

omit [DecidableEq B] in
lemma empty_ok (R : Finset (V → B)) (U : Finset V) : A.feasible R U ∅ :=
  ⟨empty_subset _,fun _ _ => False,by constructor <;> simp⟩

omit [DecidableEq B] in
theorem attained (R : Finset (V → B)) (U : Finset V) :
    ∃ G, A.feasible R U G ∧ ∀ H, A.feasible R U H → amount A.P H ≤ amount A.P G := by
  let S := R.powerset.filter (A.feasible R U)
  have he : S.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),A.empty_ok _ _⟩⟩
  obtain ⟨G,hG,hmax⟩ := S.exists_max_image (amount A.P) he
  exact ⟨G,(mem_filter.mp hG).2,fun H hH => hmax H (mem_filter.mpr ⟨mem_powerset.mpr hH.1,hH⟩)⟩

def best (R : Finset (V → B)) (U : Finset V) := Classical.choose (A.attained R U)
def loss (R : Finset (V → B)) (U : Finset V) := amount A.P R - amount A.P (A.best R U)

omit [DecidableEq B] in
lemma optimal (R : Finset (V → B)) (U : Finset V) : A.feasible R U (A.best R U) :=
  (Classical.choose_spec (A.attained _ _)).1

omit [DecidableEq B] in
lemma upper (R : Finset (V → B)) (U : Finset V) {G : Finset (V → B)}
    (h : A.feasible R U G) : A.loss R U ≤ amount A.P R - amount A.P G :=
  sub_le_sub_left ((Classical.choose_spec (A.attained _ _)).2 _ h) _

omit [DecidableEq B] in
lemma loss_le (R : Finset (V → B)) (U : Finset V) : A.loss R U ≤ amount A.P R :=
  sub_le_self _ (amount_nn _ _)

omit [DecidableEq B] in
lemma loss_empty (U : Finset V) : A.loss ∅ U ≤ 0 := by
  simpa [amount] using A.loss_le ∅ U

lemma union_ok {G H : Finset (V → B)} (hd : Disjoint R S)
    (hg : A.feasible R U G) (hh : A.feasible S U H) : A.feasible (R ∪ S) U (G ∪ H) := by
  obtain ⟨hgr,f,hf⟩ := hg
  obtain ⟨hhs,g,hg⟩ := hh
  have hn := disjoint_left.mp (hd.mono hgr hhs)
  refine ⟨union_subset_union hgr hhs,fun y => if y ∈ G then f y else g y,?_,?_,?_⟩
  · intro y hy
    split
    · exact hf.mem y (by assumption)
    · exact hg.mem y ((mem_union.mp hy).resolve_left (by assumption))
  · intro y z hy hz
    by_cases h : y ∈ G
    · rw [if_pos h] at hz
      obtain ⟨hz',he⟩ := hf.closed _ _ h hz
      exact ⟨mem_union.mpr (Or.inl hz'),by rw [if_pos h,if_pos hz',he]⟩
    rw [if_neg h] at hz
    obtain ⟨hz',he⟩ := hg.closed _ _ ((mem_union.mp hy).resolve_left h) hz
    exact ⟨mem_union.mpr (Or.inr hz'),by rw [if_neg h,if_neg (fun h => hn h hz'),he]⟩
  · intro y hy
    by_cases h : y ∈ G
    · simpa only [if_pos h] using hf.good y h
    · simpa only [if_neg h] using hg.good y ((mem_union.mp hy).resolve_left h)

lemma loss_union (hd : Disjoint R S) (U : Finset V) :
    A.loss (R ∪ S) U ≤ A.loss R U + A.loss S U := by
  have h1 := A.optimal R U
  have h2 := A.optimal S U
  refine le_trans (A.upper _ _ (A.union_ok hd h1 h2)) ?_
  unfold loss amount
  rw [sum_union hd,sum_union (hd.mono h1.1 h2.1)]
  exact le_of_eq (by ring)

lemma loss_split (h : S ⊆ R) (U : Finset V) :
    A.loss R U ≤ A.loss S U + A.loss (R \ S) U := by
  simpa only [union_sdiff_of_subset h] using
    A.loss_union (disjoint_sdiff : Disjoint S (R \ S)) U

lemma loss_label {Y : Type} [DecidableEq Y] (R : Finset (V → B)) (U : Finset V)
    (f : (V → B) → Y) (I : Finset Y) (hi : ∀ y ∈ R, f y ∈ I) :
    A.loss R U ≤ ∑ i ∈ I, A.loss (R.filter (fun y => f y = i)) U := by
  induction I using Finset.induction_on generalizing R with
  | empty =>
    have he : R = ∅ := by
      ext y
      exact ⟨fun h => False.elim (not_mem_empty _ (hi _ h)),fun h => False.elim (not_mem_empty _ h)⟩
    simpa [he] using A.loss_empty U
  | @insert i I h ih =>
    rw [sum_insert h]
    let S := R.filter (fun y => f y = i)
    refine (A.loss_split (filter_subset _ R) U).trans (add_le_add le_rfl ?_)
    have he (y) (hy : y ∈ R \ S) : f y ∈ I := by
      obtain ⟨hy,hnot⟩ := mem_sdiff.mp hy
      exact (mem_insert.mp (hi y hy)).resolve_left (fun h => hnot (mem_filter.mpr ⟨hy,h⟩))
    refine (ih _ he).trans (le_of_eq (sum_congr rfl fun j hj => ?_))
    have hj' : j ≠ i := ne_of_mem_of_not_mem hj h
    congr 1
    ext y
    simp [S]
    exact fun h _ h' => hj' (h.symm.trans h')

omit [DecidableEq B] in
lemma loss_zero (hR : 0 < mass A.P.wt (· ∈ R)) (S : Finset V) (ht : S.card ≤ A.t)
    (hw : Weak A.u A.k A.a (given A.P (· ∈ R) hR) (A.T ∪ S))
    (hf : ∀ y ∈ R, ∀ z ∈ R, ∀ i ∈ S ∩ U, z i = y i) : A.loss R U ≤ 0 := by
  refine le_trans (A.upper R U (G := R) ?_) (by simp)
  refine ⟨Subset.rfl,fun _ => (· ∈ R),fun y hy => hy,fun _ _ _ hz => ⟨hz,rfl⟩,?_⟩
  intro y hy
  exact ⟨S,hR,ht,fun z hz => hf y hy z (restrict_pos A.P.nn hz).2,hw⟩

end Task
end Frag
