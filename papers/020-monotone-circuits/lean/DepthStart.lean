import DepthReverse

/-! Initial state of the restoration. We use a single exact-size
class. The density cost is at most 2(N+1) and enters logarithmically
in the parameters of the mask estimates. -/
noncomputable section
namespace Comparison.Depth
open Finset Frag
open scoped Classical

variable {V Y X B : Type} [Fintype V] [DecidableEq V] [Fintype Y]
    [Fintype X] [Fintype B] [Nonempty B] [DecidableEq B]
    {P Q : Law Y} {b : ℝ}

omit [DecidableEq V] in
lemma draw_one (f : Finset V → ℝ) : draw 1 f = f univ := by
  rw [draw,sum_eq_single univ]
  · simp [ber]
  · intro W _ hw
    have hh : W.card < Fintype.card V := (card_le_univ W).lt_of_ne (fun he => hw (eq_univ_of_card W he))
    simp [ber,zero_pow (show Fintype.card V - W.card ≠ 0 by omega)]
  simp

def first (V : Type) [Fintype V] (Q : Law Y) : Sample (Hall Y V Y) :=
  (Sample.law Q).bind fun y => Sample.pure (y,univ,y)

omit [DecidableEq V] in
lemma first_mass (Q : Law Y) : (first V Q).mass = 1 := Sample.law_mass Q

omit [DecidableEq V] in
lemma first_pos {x : Hall Y V Y} (h : 0 < (first V Q).wt x) :
    ∃ y, 0 < Q.wt y ∧ x = (y,univ,y) := by
  obtain ⟨y,hy,he⟩ := Sample.bind_pos h
  rw [Sample.law_wt] at hy
  exact ⟨y,hy,(Sample.pure_pos he).symm⟩

omit [DecidableEq V] in
lemma first_input (h : ∀ y, Q.wt y ≤ b * P.wt y) :
    Input P (Sample.law Q) 1 b 1 (first V Q) := by
  refine ⟨(first_mass _).le,?_,?_⟩
  · intro f hf
    simp_rw [draw_one]
    change ∑ y, Q.wt y * f y univ ≤ b * (∑ y, P.wt y * f y univ)
    rw [mul_sum]
    exact sum_le_sum fun y _ => by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (h y) (hf y _)
  · intro f _
    simp_rw [draw_one,one_mul]
    exact le_rfl

variable {R A ρ G : ℝ} {μ ν : Law (V → B)} {π : Law X} {row : X → Finset V}
    {T : Finset V} {N t₀ L n : ℕ}

theorem Schedule.solve (hs : Schedule V B N R ρ G t₀ L n)
    (hN : 2 ≤ N) (hn : Fintype.card V ≤ N) (hR : 0 < R)
    (hcap : Cap R π.wt row) (hoff : ∀ i, 0 < π.wt i → Disjoint (row i) T)
    (hr : 0 < ρ) (hr' : ρ < 1) (hm : Mask ρ μ T)
    (hν : ∀ y, ν.wt y ≤ 2*((N:ℝ)+1) * μ.wt y)
    (g : ℕ → Finset V → (V → B) → Prop) (hg : ∀ i l, Step l (g i) (g (i+l)))
    (hA : 1 ≤ A)
    (S : (V → B) → Finset V) (hsz : ∀ y, 0 < ν.wt y → (S y).card ≤ t₀)
    (hseed : ∀ y, 0 < ν.wt y → ∃ (D : Finset V) (Dlaw : Law (V → B)), Pattern G Dlaw D ∧
      ∀ E A' W, A' ∪ W ⊆ E → Disjoint W (S y) → Post N ρ Dlaw D E →
      Transfer π row (fun z => denied π row A N L (S z)) L (g 0) (y,univ,y) (A',W)) :
    Finish g n := by
  obtain ⟨p,v,t,ε,h,j,he,hj,hp,hpost,hc⟩ := hs.masks
  have hh : Input μ (Sample.law ν) 1 (2*((N:ℝ)+1)) 1 (first V ν) := first_input hν
  refine hc.finish hN hn hR hp hcap hoff hr hr' hm (by positivity) he g hg zero_le_one hh
    (fun z => denied π row A N L (S z)) ?_ ?_ ?_
  · refine (Sample.le _ (g:=fun _ => cut N (98*L)) (fun _ _ =>
      denied_mass π row hN hn hA _ _)).trans_eq ?_
    rw [Sample.const,Sample.law_mass,one_mul]
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := first_pos hx
    obtain ⟨D,Q,hQ,hready⟩ := hseed y hy
    refine ⟨S y,hsz _ hy,le_trans (h.act_test ?_) (hpost _ _ hQ)⟩
    exact fun E A' W hw => hready _ _ _ (hw.trans inter_subset_right)
  rw [first_mass]; linarith
end Comparison.Depth
