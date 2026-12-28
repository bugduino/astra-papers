import FragWeakBridge
import FragBranch

/-! Counting forbidden local patterns after deleting a small part of a word
law. The bounds apply uniformly for all finite alphabets. -/
noncomputable section
namespace Frag
open Comparison Finset
open scoped Classical
variable {V B : Type} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
  [Nonempty B] {G q d a ε r : ℝ} {S : (V → B) → Prop} {T : Finset V}
  {P : Law (V → B)} {u k N : ℕ}

def Local (G : ℝ) (P : Law (V → B)) (T : Finset V) :=
  ∀ E, Disjoint E T → ∀ w : V → B,
    mass P.wt (fun y => ∀ e ∈ E, y e = w e) ≤ 2 * (G^E.card)⁻¹

theorem Local.event (h : Local G P T) (_hG : 0 < G)
    {R : Finset V} (hr : Disjoint R T) (D : (V → B) → Prop)
    (hD : ∀ y w, D y → (∀ e ∈ R, y e = w e) → D w) :
    mass P.wt D ≤ 2 * ((Fintype.card B:ℝ)/G)^R.card * mass (Law.uniform (V → B)).wt D := by
  let L := Law.uniform (V → B)
  have he : mass P.wt D * ((Fintype.card B:ℝ)^R.card)⁻¹ ≤
      ∑ w, (if D w then L.wt w else 0) * mass P.wt (fun y => ∀ i ∈ R, y i = w i) := by
    unfold mass
    rw [sum_mul]
    simp_rw [mul_sum]
    rw [sum_comm (s := univ) (t := univ)]
    refine sum_le_sum fun y _ => ?_
    rw [← uniform_spec y R]
    unfold mass
    rw [mul_sum]
    refine sum_le_sum fun w _ => ?_
    have hnn := P.nn y
    have hn' := L.nn w
    by_cases hw : ∀ i ∈ R, w i = y i
    · have hy : ∀ i ∈ R, y i = w i := fun i hi => (hw i hi).symm
      by_cases hh : D y
      · rw [if_pos hh, if_pos hw, if_pos (hD y w hh hy), if_pos hy, mul_comm]
      · simp only [if_neg hh,if_pos hy,if_pos hw,zero_mul]
        split <;> simp [mul_nonneg,hnn,hn']
    · have hy : ¬ ∀ i ∈ R, y i = w i := fun h => hw fun i hi => (h i hi).symm
      simp [hw,hy]
  have hb : mass P.wt D * ((Fintype.card B:ℝ)^R.card)⁻¹ ≤
      mass L.wt D * (2 * (G^R.card)⁻¹) := by
    refine he.trans ?_
    unfold mass
    rw [sum_mul]
    exact sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h R hr w)
      (by split <;> simp [L.nn])
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)] at hb
  refine hb.trans (le_of_eq ?_)
  rw [div_pow,div_eq_mul_inv]
  change _ = _ * mass L.wt D
  ring

lemma uniform_avoid {M : Finset (Finset V)} (hm : MatchingOff u T M) (w : V → B) :
    mass (Law.uniform (V → B)).wt (Avoids M w) ≤ (1-(1/(Fintype.card B:ℝ))^u)^M.card := by
  let F (y : V → B) := agreeSet w (univ,y)
  have hi {E : Finset V} {y : V → B} : E ⊆ F y ↔ ∀ i ∈ E, y i = w i := by
    exact ⟨fun h i hi => (mem_filter.mp (h hi)).2,
      fun h i hi => mem_filter.mpr ⟨mem_univ _,h i hi⟩⟩
  have he : push (Law.uniform (V → B)).wt F = ber (1/Fintype.card B) := by
    apply by_contains
    intro E
    rw [push_event,ber_contains (by positivity)]
    simp_rw [hi]
    rw [uniform_spec,div_pow,one_pow,one_div]
  have hp : 0 < 1 / (Fintype.card B:ℝ) := by positivity
  have hp1 := rate_le_one (r := 1) le_rfl B
  calc
    _ = mass (ber (1/Fintype.card B)) (NoSet M) := by
      rw [← he,push_event]
      simp only [NoSet, hi]; rfl
    _ ≤ _ := by
      rw [noSet_prob hp hm.disj,← prod_const]
      refine prod_le_prod ?_ ?_
      · exact fun E _ => sub_nonneg.mpr (pow_le_one₀ hp.le hp1)
      · exact fun E he => sub_le_sub_left (pow_le_pow_of_le_one hp.le hp1 (hm.size _ he)) _

theorem Local.weak (h : Local G P T) (hG : 0 < G) (hg : G ≤ Fintype.card B)
    (hs : 1/2 ≤ mass P.wt S) (hs' : 0 < mass P.wt S)
    (hc : ∀ j : ℕ, k ≤ j →
      4*((Fintype.card B:ℝ)/G)^(u*j) * (1-(1/(Fintype.card B:ℝ))^u)^j ≤ a^j) :
    Weak u k a (given P S hs') T := by
  intro M hm hk w
  have hr : Disjoint (places M) T := by
    refine disjoint_left.mpr fun i hi ht => ?_
    obtain ⟨E,he,hE⟩ := mem_biUnion.mp hi
    exact disjoint_left.mp (hm.off _ he) hE ht
  have he := h.event hG hr (Avoids M w) fun y z hy hz E he hE =>
    hy E he (fun i hi => (hz i (in_places he hi)).trans (hE i hi))
  have hg' := (one_le_div hG).mpr hg
  have he' := mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hg' (places_card hm)) (show (0:ℝ) ≤ 2 by norm_num))
      (uniform_avoid hm w) (mass_nn (Law.uniform _).nn _) (by positivity)
  have hh := he.trans he'
  change mass (restrict P.wt S) _ ≤ _
  rw [restrict_mass]
  refine le_trans (div_le_div₀ (mass_nn P.nn (Avoids M w))
    (mass_subset P.nn (fun _ _ h => h.2)) (by norm_num : (0:ℝ) < 1/2) hs) ?_
  refine le_trans ?_ (hc _ hk)
  linarith

end Frag
