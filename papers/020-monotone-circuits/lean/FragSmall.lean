import FragRows
import Mathlib.Data.Fintype.Pi

/-! Small forbidden sets and full rows of the index gadget. -/
noncomputable section
namespace Frag
open Finset
open scoped Classical
variable {V X : Type*} [Fintype V] [DecidableEq V] [Fintype X] {μ f : X → ℝ}
  {row : X → Finset V} {q R A B t : ℝ} {k b : ℕ}

omit [Fintype V] in
lemma avoid_many (h : Cap B μ row) (hm : ∑ i, μ i = 1) (T : Finset V) :
    1 - T.card / B ≤ mass μ (fun y => Disjoint (row y) T) := by
  have hh : mass μ (fun y => ¬ Disjoint (row y) T) ≤ T.card / B := by
    refine le_trans (mass_cover h.nn T (fun v i => v ∈ row i) ?_) ?_
    · intro i _ hi
      obtain ⟨v,hv,ht⟩ := not_disjoint_iff.mp hi
      exact ⟨v,ht,hv⟩
    refine le_trans (sum_le_sum (g := fun _ => B⁻¹)
      (fun v _ => by simpa using cap_mass h {v})) ?_
    rw [sum_const,nsmul_eq_mul,div_eq_mul_inv]
  rw [mass_neg μ (fun y => Disjoint (row y) T), hm] at hh
  linarith

/-- The no-query case: the first group already suffices after deleting
rows meeting a forbidden cell. Use a maximal score in that group. -/
theorem prepare_small (hc : Cap R μ row) (S : X → Prop) (f : X → ℝ)
    (hA : 0 < A) (hab : A + b ≤ B) (hbr : B ≤ R) (ht : 0 < t)
    (hu : Budget R B t k) (q : ℝ) :
    mass μ (exceptional row μ f S q A b k) ≤ t := by
  by_contra! hbig
  have hB : 0 < B := by linarith [(show (0:ℝ) ≤ b by positivity)]
  obtain ⟨G,I,hg,hs,hlo⟩ := maximize hc.nn (ht.trans hbig) hB row
  have hi := group_size hc hg (hbig.le.trans hlo) hB hbr ht hu
  obtain ⟨i,_,hiG⟩ := mass_pos hg.pos
  obtain ⟨x,hx,hmax⟩ := (univ.filter G).exists_max_image f
    ⟨i,mem_filter.mpr ⟨mem_univ _,hiG⟩⟩
  have hx' := (mem_filter.mp hx).2
  obtain ⟨T,htb,hfail⟩ := (hs x hx').2
  let H (y : X) := G y ∧ Disjoint (rest row I y) T
  have hr : A/B ≤ mass (restrict μ G) H := by
    refine le_trans ?_ ((avoid_many hg.cap (restrict_sum hg.pos) T).trans ?_)
    · rw [le_sub_iff_add_le, ← add_div, div_le_one hB]
      exact le_trans (add_le_add le_rfl (by exact_mod_cast htb)) hab
    · exact mass_subset hg.cap.nn fun y hy h => ⟨(restrict_pos hc.nn hy).2,h⟩
  have hsub : ∀ i, H i → G i := fun _ h => h.1
  have hgroup : Group μ row A H I := by
    have hh := lt_of_lt_of_le (by positivity) hr
    rw [restrict_sub hsub] at hh
    refine ⟨pos_of_mul_pos_left (by simpa [div_eq_mul_inv] using hh)
      (inv_nonneg.mpr hg.pos.le),fun i hi => hg.common i hi.1,?_⟩
    have ha : A/B ≤ 1 := (div_le_one hB).mpr (by linarith [(show (0:ℝ) ≤ b by positivity)])
    have hz := cap_restrict hg.cap hB (by positivity) ha hr
    rw [mul_div_cancel₀ _ hB.ne', restrict_restrict hg.pos hsub] at hz
    exact hz
  have hwin (W : Finset V) : Win μ row f S x T A k (row x ∪ (W \ T)) :=
    ⟨H,I,hgroup,hi,(hg.common x hx').trans subset_union_left,fun y hy =>
      ⟨(hs y hy.1).1,hmax y (mem_filter.mpr ⟨mem_univ _,hy.1⟩),hy.2⟩⟩
  norm_num [fail,hwin] at hfail

section Index
variable {J M : Type*} [Fintype J] [Fintype M] [DecidableEq J] [DecidableEq M]

def pointers (x : J → M) := univ.image fun i => (i,x i)

omit [Fintype M] in
lemma pointer_mem (x : J → M) (p : J × M) : p ∈ pointers x ↔ x p.1 = p.2 := by
  rcases p with ⟨i,m⟩
  simp [pointers]

lemma pointer_count (T : Finset (J × M)) (x : J → M) (hx : T ⊆ pointers x) :
    (univ.filter fun y : J → M => T ⊆ pointers y).card * Fintype.card M ^ T.card ≤
      Fintype.card (J → M) := by
  let U := T.image Prod.fst
  have hu : U.card = T.card := by
    refine card_image_iff.mpr fun p hp q hq h => Prod.ext h ?_
    exact ((pointer_mem x p |>.mp (hx hp)).symm.trans (congrArg x h)).trans
      ((pointer_mem x q).mp (hx hq))
  have hc : (univ.filter fun y : J → M => T ⊆ pointers y).card ≤
      Fintype.card (↥(Uᶜ : Finset J) → M) := by
    rw [← card_univ]
    refine card_le_card_of_injOn (fun y i => y i.val) (by simp) ?_
    intro y hy z hz he
    funext j
    by_cases hj : j ∈ U
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
      exact ((pointer_mem y p).mp ((mem_filter.mp hy).2 hp)).trans
        ((pointer_mem z p).mp ((mem_filter.mp hz).2 hp)).symm
    · exact congrFun he ⟨j,mem_compl.mpr hj⟩
  refine (Nat.mul_le_mul_right _ hc).trans ?_
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_coe,← pow_add,← hu,card_compl,
    Nat.sub_add_cancel (card_le_univ U)]

theorem pointer_cap [Nonempty M] :
    Cap (Fintype.card M : ℝ) (fun _ : J → M => (Fintype.card (J → M) : ℝ)⁻¹) pointers := by
  refine cap_of_mass (fun _ => by positivity) fun T => ?_
  unfold mass
  simp only [← sum_filter, sum_const, nsmul_eq_mul]
  by_cases h : ∃ x, T ⊆ pointers x
  · obtain ⟨x,hx⟩ := h
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity),← div_eq_inv_mul,le_div_iff₀ (by positivity)]
    exact_mod_cast pointer_count T x hx
  · push_neg at h
    simp [h]

end Index
end Frag
