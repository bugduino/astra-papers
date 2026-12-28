import FragBranch

/-! A square-root potential pays for splitting a large avoidance branch.
It uses exact label counts and the independent-mask moment, so no separate
tail event for the number of labels is necessary. -/
noncomputable section
namespace Frag
open Comparison Finset
open Sparse (ref)
open scoped Classical
variable {V B : Type} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
  {D W U : Finset V} {M H : Finset (Finset V)} {p d ε : ℝ}

lemma root_split {c x y : ℝ} (_hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hyx : y ≤ x) (h : 2*c*Real.sqrt x ≤ Real.sqrt y) :
    Real.sqrt (x-y) + c * Real.sqrt y ≤ Real.sqrt x := by
  have ha := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg y)
  rw [← sq,Real.sq_sqrt hy] at ha
  have hb : 2 * Real.sqrt (x-y) * Real.sqrt x ≤ x-y+x := by
    nlinarith [sq_nonneg (Real.sqrt (x-y) - Real.sqrt x),
      Real.sq_sqrt (sub_nonneg.mpr hyx), Real.sq_sqrt hx]
  rcases hx.eq_or_lt with h0|hx'
  · have hy' := hyx.antisymm (h0.symm.trans_le hy)
    simp [← h0,hy']
  · apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hx')
    nlinarith [Real.sq_sqrt hx]

namespace Task
variable {A : Task V B} {R Y : Finset (V → B)}

def target (A : Task V B) (ε d : ℝ) (M : Finset (Finset V)) (Y : Finset (V → B)) :=
  ε * d^M.card * Real.sqrt (amount A.P Y)

def Refined (A : Task V B) (ε d p : ℝ) (R : Finset (V → B)) (D W : Finset V)
    (M : Finset (Finset V)) := taskMean A p R D W ≤ A.target ε d M R

def rank (R : Finset (V → B)) (M : Finset (Finset V)) :=
  Fintype.card (Finset V) - M.card + R.card

omit [DecidableEq B] [Fintype B] in
lemma rank_decr (hy : Y ⊆ R) (hd : Disjoint H M) (hh : 0 < H.card) :
    rank Y (M ∪ H) < rank R M := by
  have hc := card_le_univ (M ∪ H)
  have he := card_union_of_disjoint hd.symm
  have hy' := card_le_card hy
  unfold rank
  omega

lemma label_cost (h : A.Path R D W M) (hp : 0 < p) (h1 : p ≤ 1) (he : 0 ≤ ε) (hd : 0 ≤ d)
    (hh : MatchingOff A.u (A.T ∪ places M) H) (hk : 0 < H.card) (w : V → B)
    (ih : ∀ {R' D' W'}, rank R' (M ∪ H) < rank R M → A.Path R' D' W' (M ∪ H) →
      A.Refined ε d p R' D' W' (M ∪ H)) (U : Finset V) :
    taskMean A p (branch R H w) (D \ places H) (W ∪ U) ≤
      (Fintype.card B:ℝ)^U.card * A.target ε d (M ∪ H) (branch R H w) := by
  let f (y : V → B) (i : ↥U) := y i
  let Y := branch R H w
  let S (v : ↥U → B) := Y.filter (fun y => f y = v)
  have hy : Y ⊆ R := filter_subset _ _
  have hsub (v) : S v ⊆ Y := filter_subset _ _
  have hh' (v : ↥U → B) : taskMean A p (S v) (D \ places H) (W ∪ U) ≤ A.target ε d (M ∪ H) Y := by
    have hs := (hsub v).trans hy
    refine le_trans (ih (rank_decr hs (match_grow h.ok hh).1 hk)
      (h.grow hs hh w (fun y h => (mem_filter.mp (hsub _ h)).2) ?_)) ?_
    · intro y hy z hz i hi
      exact congrFun ((mem_filter.mp hz).2.trans (mem_filter.mp hy).2.symm) ⟨i,hi⟩
    · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (amount_le _ (hsub v))) (by positivity)
  have hs : taskMean A p Y (D \ places H) (W ∪ U) ≤
      ∑ v, taskMean A p (S v) (D \ places H) (W ∪ U) := by
    unfold taskMean ref
    conv_rhs => rw [sum_comm]
    refine sum_le_sum fun Z _ => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (A.loss_label Y _ f univ (fun _ _ => mem_univ _))
      (ber_nn hp.le h1 _)
  refine hs.trans ((sum_le_sum (fun v _ => hh' v)).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_coe,Nat.cast_pow]

lemma branch_cost (h : A.Path R D W M) (hp : 0 < p) (h1 : p ≤ 1) (he : 0 ≤ ε) (hd : 0 ≤ d)
    (hh : MatchingOff A.u (A.T ∪ places M) H) (hk : 0 < H.card) (w : V → B)
    (ih : ∀ {R' D' W'}, rank R' (M ∪ H) < rank R M → A.Path R' D' W' (M ∪ H) →
      A.Refined ε d p R' D' W' (M ∪ H)) :
    taskMean A p (branch R H w) D W ≤
      (1-p+p*(Fintype.card B:ℝ))^(A.u*H.card) * A.target ε d (M ∪ H) (branch R H w) := by
  let E := D ∩ places H
  have hdis : Disjoint E (D \ places H) := by
    exact disjoint_left.mpr fun i hi hi' => (mem_sdiff.mp hi').2 (mem_inter.mp hi).2
  have heq : E ∪ (D \ places H) = D := by
    ext i
    simp [E]
    tauto
  let Y := branch R H w
  have hh' : taskMean A p Y D W =
      ref p E (fun U => taskMean A p Y (D \ places H) (W ∪ U)) := by
    unfold taskMean
    simp_rw [union_assoc]
    rw [← ref_split hp hdis (fun U => A.loss Y (W ∪ U)),heq]
  rw [hh']
  refine le_trans (ref_mono hp.le h1 (fun U _ => label_cost h hp h1 he hd hh hk w ih U)) ?_
  rw [ref_scale,ref_count hp]
  by_cases hb : Nonempty B
  · have hB : (1:ℝ) ≤ Fintype.card B := by exact_mod_cast Fintype.card_pos
    have hh : 1 ≤ 1-p+p*(Fintype.card B:ℝ) := by nlinarith
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hh
      ((card_le_card inter_subset_right).trans (places_card ‹MatchingOff _ _ H›)))
      (by unfold target; positivity)
  · have he : Y = ∅ := by
      ext y
      obtain ⟨e,he⟩ := card_pos.mp hk
      obtain ⟨v,_⟩ := hh.ne e he
      exact (hb ⟨y v⟩).elim
    simp [← show Y = branch R H w from rfl,he,target,amount]

end Task
end Frag
