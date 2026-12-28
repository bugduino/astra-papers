import DepthBridge
import FragMask
import FragShatter
import FragShrinkMask

/-! The shortest list. Pass from many acceptable mask pairs to a
single shattered retained fragment by spread and the mask coupling. -/
noncomputable section
namespace Comparison.Depth
open Finset Frag
open scoped Classical
variable {V Y B : Type} [Fintype V] [DecidableEq V] [Fintype B] [Nonempty B]
    [Fintype Y] {p v t ρ b d ε c q R : ℝ} {P Q : Law (V → B)}
    {s : Sample (Pair V (V → B))} {T : Finset V}
    {ret : Finset V → Finset V → Prop} {n L : ℕ}

theorem mask_follows [DecidableEq B] (hm : Mask ρ P T)
    (hr : 0 < ρ) (hr' : ρ < 1) (hc : 0 < c)
    (hd : ∀ y, Q.wt y ≤ c * P.wt y) (ht : 0 < t) (ht' : t ≤ 1)
    (he : t * Real.log (2*c) ≤ (1/16:ℝ)^2) :
    Follows (fun y => 0 < Q.wt y) T (ρ/Fintype.card B*t) (1/8) := by
  intro w
  obtain ⟨K,hn,hu,hy,hg⟩ := mask_coupling hm hr hr' hc hd ht ht' (by norm_num) he w
  rw [fail_mass,mass_neg,ber_sum]
  have hh : ∑ W, mass (K W) (fun y => ∀ i ∈ W \ T, y i = w i) ≤
      mass (ber (ρ/Fintype.card B*t)) (Realizable (fun y => 0 < Q.wt y) T w) := by
    refine sum_le_sum fun W _ => ?_
    split
    · exact (mass_le (hn _) _).trans_eq (hu _)
    · rename_i h
      by_contra! hpos
      obtain ⟨y,hky,hw⟩ := mass_pos hpos
      exact h ⟨y,hky.trans_le ((single_le_sum (f:=fun U => K U y)
        (fun U _ => hn U y) (mem_univ W)).trans_eq (hy _)),hw⟩
  linarith

def inside (ret : Finset V → Finset V → Prop) (a : Masks V) (F : Finset V) :=
  ret a.2 F ∧ F ⊆ a.1

theorem inside_good (hR : 0 < R) (hv : v ≤ 1)
    (hq : (rounds (Fintype.card V) : ℝ) * 2^24 ≤ q*(R/2))
    (hn : 0 < n) (hb : (↑(4*n : ℕ) : ℝ)*q ≤ v)
    {W : Finset V} (hs : Supports (R/2) (ret W)) :
    fail v (fun A => Supports (v/(2*q)) (inside ret (A,W))) ≤ (2/3:ℝ)^n := by
  obtain ⟨μ,hμ,hm,hret⟩ := hs
  have hh := maskspread (row:=id) (π:=μ) (R:=R/2) ⟨hμ.nn,hμ.cap⟩ hm
    (fun _ _ => card_le_univ _) (half_pos hR) hq hn hb hv
  have hq' := pos_of_mul_pos_left (lt_of_lt_of_le (by unfold rounds; positivity) hq)
    (half_pos hR).le
  have hv0 : 0 ≤ v := le_trans (by positivity) hb
  rw [fail_mass] at hh ⊢
  refine le_trans (mass_subset (ber_nn hv0 hv) ?_) hh
  rintro A _ hbad ⟨ν,hν,hν',h⟩
  apply hbad
  refine ⟨ν,hν,hν',?_⟩
  intro F hf
  obtain ⟨ha,G,hg,rfl⟩ := h F hf
  exact ⟨hret G hg,ha⟩

theorem inside_fail (hR : 0 < R) (hv : v ≤ 1) (hp : 0 < p) (hp' : p ≤ 1)
    (hq : (rounds (Fintype.card V) : ℝ) * 2^24 ≤ q*(R/2))
    (hn : 0 < n) (hb : (↑(4*n : ℕ) : ℝ)*q ≤ v)
    (hs : fail p (fun W => Supports (R/2) (ret W)) ≤ 3 * tiny L) :
    draw v (fun A => draw p (fun W => ind
      (fun a => ¬ Supports (v/(2*q)) (inside ret a)) (A,W))) ≤ (2/3:ℝ)^n + 3*tiny L := by
  rw [draw_swap]
  let g (W : Finset V) := Supports (R/2) (ret W)
  let f (W : Finset V) := ind (fun W => ¬g W) W
  have hq' := pos_of_mul_pos_left (lt_of_lt_of_le (by unfold rounds; positivity) hq)
    (half_pos hR).le
  have hv0 : 0 ≤ v := le_trans (by positivity) hb
  refine le_trans (draw_le hp.le hp' (g:=fun W => (2/3:ℝ)^n + f W) ?_) ?_
  · intro W
    by_cases hw : g W
    · have h := inside_good hR hv hq hn hb hw
      rw [← draw_bad] at h
      exact h.trans (le_add_of_nonneg_right (ind_nn _ _))
    · have he : f W = 1 := by simp [f,ind,hw]
      refine le_trans (draw_le hv0 hv (g:=fun _ => 1) ?_) ?_
      · intro A; unfold ind; split <;> norm_num
      dsimp only; rw [draw_const,he]
      exact le_add_of_nonneg_left (by positivity)
  · have hh : draw p (fun W => (2/3:ℝ)^n + f W) =
        (2/3:ℝ)^n + draw p f := by
      rw [draw,draw]; simp [mul_add,sum_add_distrib,← sum_mul (f:=ber p),ber_sum]
    rw [hh]
    exact add_le_add_left (show draw p f ≤ _ from (draw_bad _ g).le.trans hs) _


omit [Nonempty B] in
theorem Output.select (ho : Output P v p b d s)
    (hv : 0 < v) (hv' : v ≤ 1) (hp : 0 < p) (hp' : p ≤ 1)
    (hd : 0 ≤ d) (he : 0 < ε) (G : Masks V → Prop)
    (hg : draw v (fun A => draw p (fun W => ind (fun a => ¬ G a) (A,W))) ≤ c)
    (hm : ε + d*c < s.mass) : ∃ a : Masks V, covered s v p ε a ∧ G a := by
  by_contra! hbad
  have hh : s.mass ≤ s.prob (fun a => ¬ covered s v p ε a.1) +
      s.prob (fun a => ¬ G a.1) := by
    unfold Sample.prob
    rw [← s.add]
    apply s.le
    intro a _
    by_cases h : covered s v p ε a.1
    · simp [ind,h,hbad _ h]
    simp [ind,h]
    split <;> norm_num
  have h₁ := ho.joint (fun _ a => ind (fun a => ¬ G a) a) (fun _ _ => ind_nn _ _)
  rw [Sample.const,Sample.law_mass,one_mul] at h₁
  exact (not_le.mpr hm) (hh.trans (add_le_add (Output.uncovered s hv.le hv' hp.le hp' he.le)
    (h₁.trans (mul_le_mul_of_nonneg_left hg hd))))

structure EndCost (V B : Type) [Fintype V] [Fintype B] (R ρ v d ε : ℝ) (L : ℕ) : Prop where
  conditions : ∃ (q t : ℝ) (n : ℕ),
    (rounds (Fintype.card V) : ℝ) * 2^24 ≤ q*(R/2) ∧
    0 < n ∧ (↑(4*n : ℕ) : ℝ)*q ≤ v ∧
    ε + d*((2/3:ℝ)^n + 3*tiny L) < 1/2 ∧
    0 < t ∧ t ≤ 1 ∧ t * Real.log (2*(d/ε)) ≤ (1/16:ℝ)^2 ∧
    (rounds (Fintype.card V) : ℝ) * 2^24 ≤
      (ρ / Fintype.card B * t) / Fintype.card B * (v/(2*q))

def Solves (goal : Finset V → (V → B) → Prop) (L : ℕ) :=
  ∃ F : Finset V, F.card ≤ L ∧ ∀ w : V → B, ∃ y, goal F y ∧ ∀ i ∈ F, y i = w i

theorem Output.final [DecidableEq B] {goal : Finset V → (V → B) → Prop}
    (ho : Output P v p b d s)
    (hv : 0 < v) (hv' : v ≤ 1) (hp : 0 < p) (hp' : p ≤ 1)
    (hR : 0 < R) (hd : 0 < d) (he : 0 < ε)
    (hr : 0 < ρ) (hr' : ρ < 1) (hm : Mask ρ P T)
    (hc : EndCost V B R ρ v d ε L)
    (hlen : ∀ W F, ret W F → F.card ≤ L ∧ Disjoint F T)
    (hs : fail p (fun W => Supports (R/2) (ret W)) ≤ 3 * tiny L)
    (ha : Active ret goal s) (hlo : 1/2 ≤ s.mass) :
    Solves goal L := by
  obtain ⟨q,t,n,hq,hn,hb,hcost,ht,ht',hsh,hh⟩ := hc.conditions
  have hq' := pos_of_mul_pos_left (lt_of_lt_of_le (by unfold rounds; positivity) hq)
    (half_pos hR).le
  obtain ⟨m,hcov,μ,hμ,hμ',hret⟩ := ho.select hv hv' hp hp' hd.le he _
    (inside_fail hR hv' hp hp' hq hn hb hs) (hcost.trans_le hlo)
  have hpos := hcov.pos hv.le hv' hp.le hp' he.le
  let Q := after s m hpos
  have hf := mask_follows hm hr hr' (div_pos hd he)
    (ho.after_bound hcov hpos he hd.le) ht ht' hsh
  have hρt : ρ / Fintype.card B * t ≤ 1 :=
    (mul_le_of_le_one_right (by positivity) ht').trans
      ((div_le_one (by positivity)).mpr (hr'.le.trans (by exact_mod_cast Fintype.card_pos)))
  have hbad := shatter_spread hf (by positivity) hρt (by norm_num) (by positivity) hμ hh
  rw [mass_neg,hμ'] at hbad
  obtain ⟨F,hF,hshade⟩ := mass_pos (show 0 < mass μ (Shatter (fun y => 0 < Q.wt y) T)
    from by change 0 < mass μ (Shatter (fun y => 0 < (after s m hpos).wt y) T); linarith)
  obtain ⟨hret',hsub⟩ := hret F hF
  obtain ⟨hsize,hoff⟩ := hlen _ _ hret'
  refine ⟨F,hsize,?_⟩
  intro w
  obtain ⟨y,hy,hval⟩ := hshade w
  change 0 < s.wt (m,y) / marginal s m at hy
  exact ⟨y,ha m y ((div_pos_iff_of_pos_right hpos).mp hy) _ hret' hsub,
    fun i hi => hval _ (mem_sdiff.mpr ⟨hi,disjoint_left.mp hoff hi⟩)⟩

end Comparison.Depth
