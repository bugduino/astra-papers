import Matching
import EdgeKernel

/-! Last selection of Section 9. The conditional kernel is used for
spread only after obtaining joint success under its unconditional law. -/
noncomputable section
namespace Comparison.Matching
open Finset Frag Edges
open scoped Classical
variable {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E] [DecidableEq E]
  {p q R A : ℝ} {μ : X → ℝ} {F : X → Finset E} {K : X → Finset E → ℝ}

omit [DecidableEq E] in
theorem kernel_choice (P : Law X) (h : Kernel P.wt F p q K)
    (hm : (fun Z => ∑ x, P.wt x * K x Z) = ber q)
    (S : X → Prop) (hs : 1/10 ≤ mass P.wt S) (H : Finset E → Prop)
    (hh : fail q H ≤ 1/20) :
    ∃ x, 0 < P.wt x ∧ S x ∧ 1/25 ≤ mass (K x) H := by
  have he : (∑ x, P.wt x * mass (K x) (fun U => ¬ H U)) = fail q H := by
    rw [fail_mass,← hm]
    unfold mass
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun U _ => by by_cases hu : H U <;> simp [hu]
  by_contra hn
  have h1 := mass_markov P.nn (P := S) (t := 24/25) (fun x => mass_nn (h.nn x) (fun U => ¬ H U))
    (fun x hx hS => by
      have hb : mass (K x) H < 1/25 := lt_of_not_ge fun ha => hn ⟨x,hx,hS,ha⟩
      rw [mass_neg,h.full]; linarith)
  linarith

variable {row : Y → Finset E} {ν : Y → ℝ}

theorem selected_cap (h : Kernel μ F p q K) {x : X} (hh : 1/25 ≤ mass (K x) (Hit row ν))
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < A) (hA : 25*q*A ≤ p) :
    ∃ P : Law Y, Cap A P.wt row ∧ Inside P (fun y => 0 < ν y ∧ Disjoint (row y) (F x)) := by
  have ip := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/25) hh
  obtain ⟨Z,_,y,hy,_⟩ := mass_pos ip
  let f (U : Finset E) := if h : Hit row ν U then Classical.choose h else y
  let w := restrict (K x) (Hit row ν)
  have hn := restrict_nn (h.nn x) (Hit row ν)
  have hs (U) (hu : 0 < w U) : 0 < ν (f U) ∧ row (f U) ⊆ U ∧ Disjoint U (F x) := by
    obtain ⟨hw,h'⟩ := restrict_pos (h.nn x) hu
    simp only [f,dif_pos h']
    exact ⟨(Classical.choose_spec h').1,(Classical.choose_spec h').2,h.safe _ _ hw⟩
  let P : Law Y := ⟨push w f,push_nn hn f,by rw [push_mass]; exact restrict_sum ip⟩
  refine ⟨P,cap_of_mass P.nn ?_,?_⟩
  · intro T
    by_cases ht : T = ∅
    · simpa [ht,mass] using P.total.le
    have hc : 1 ≤ T.card := card_pos.mpr (nonempty_iff_ne_empty.mpr ht)
    change mass (push w f) _ ≤ _
    rw [push_event]
    have hb := mass_subset hn (P := fun U => T ⊆ row (f U)) (Q := fun U => T ⊆ U)
      (fun U hu he => he.trans (hs U hu).2.1)
    refine hb.trans ?_
    rw [restrict_mass,div_le_iff₀ ip]
    apply (mass_subset (h.nn x) (Q := fun U => T ⊆ U) (fun _ _ h => h.2)).trans
    apply (h.cap x T).trans
    rw [← div_eq_inv_mul,le_div_iff₀ (by positivity),← mul_pow]
    have hq' : q/p*A ≤ 1/25 := by rw [div_mul_eq_mul_div,div_le_div_iff₀ hp (by norm_num)]; linarith
    have hl := pow_le_pow_of_le_one (by positivity : 0 ≤ q/p*A) (show q/p*A ≤ 1 by linarith) hc
    exact hl.trans (by simpa using hq'.trans hh)
  · intro a ha'
    obtain ⟨U,hu,rfl⟩ := push_pos ha'
    obtain ⟨hν,hr,hd⟩ := hs U hu
    exact ⟨hν,Disjoint.mono_left hr hd⟩

theorem select_residual {j : ℕ} (P : Law X) (h : Kernel P.wt F p q K)
    (hm : (fun Z => ∑ x, P.wt x * K x Z) = ber q)
    (S : X → Prop) (hs : 1/10 ≤ mass P.wt S)
    (hν : Cap R ν row) (h1 : ∑ y, ν y = 1) (hj : ∀ y, 0 < ν y → (row y).card ≤ j)
    (hr : 0 < R) (hp : 0 < p) (hq : 0 < q) (hq' : q ≤ 1)
    (ha : 0 < A) (hA : 25*q*A ≤ p) (hqR : (rounds j : ℝ)*2^24 ≤ q*R) :
    ∃ x, 0 < P.wt x ∧ S x ∧ ∃ P' : Law Y, Cap A P'.wt row ∧
      Inside P' (fun y => 0 < ν y ∧ Disjoint (row y) (F x)) := by
  obtain ⟨x,hx,hS,hh⟩ := kernel_choice P h hm S hs _ (hit hν h1 hj hr hqR hq')
  exact ⟨x,hx,hS,selected_cap h hh hp hq ha hA⟩

end Comparison.Matching
