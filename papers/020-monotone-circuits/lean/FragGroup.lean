import FragLight

/-! Conditional finite laws and the maximizing rule for row groups. -/
noncomputable section
namespace Frag
open Finset
open scoped Classical
variable {V X : Type*} [Fintype V] [DecidableEq V] [Fintype X] {μ : X → ℝ}
  {row : X → Finset V} {P Q : X → Prop} {R A : ℝ}

def restrict (μ : X → ℝ) (P : X → Prop) (i : X) := if P i then μ i / mass μ P else 0

lemma restrict_nn (hn : ∀ i, 0 ≤ μ i) (P : X → Prop) (i : X) : 0 ≤ restrict μ P i := by
  unfold restrict
  split
  · exact div_nonneg (hn _) (mass_nn hn P)
  · exact le_rfl

lemma restrict_pos (hn : ∀ i, 0 ≤ μ i) {i : X} (hi : 0 < restrict μ P i) : 0 < μ i ∧ P i := by
  unfold restrict at hi
  split at hi
  · exact ⟨(hn i).lt_of_ne (by intro h; simp [← h] at hi), by assumption⟩
  · exact False.elim (lt_irrefl _ hi)

lemma restrict_mass (μ : X → ℝ) (P Q : X → Prop) :
    mass (restrict μ P) Q = mass μ (fun x => P x ∧ Q x) / mass μ P := by
  unfold mass
  rw [sum_div]
  refine sum_congr rfl fun x _ => ?_
  by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp,hq,restrict,mass]

lemma restrict_sub (hpq : ∀ i, Q i → P i) :
    mass (restrict μ P) Q = mass μ Q / mass μ P := by
  rw [restrict_mass]
  have h : (fun x => P x ∧ Q x) = Q := funext fun x => propext
    ⟨fun h => h.2, fun h => ⟨hpq x h,h⟩⟩
  rw [h]

lemma restrict_sum (hm : 0 < mass μ P) : ∑ i, restrict μ P i = 1 := by
  have hh : (∑ i, restrict μ P i) = mass μ P / mass μ P := by
    conv_rhs => lhs; unfold mass
    rw [sum_div]
    simp [restrict, ite_div]
  exact hh.trans (div_self hm.ne')

lemma restrict_restrict (hm : 0 < mass μ P) (h : ∀ i, Q i → P i) :
    restrict (restrict μ P) Q = restrict μ Q := by
  funext i
  unfold restrict
  rw [show (fun i => if P i then μ i / mass μ P else 0) = restrict μ P by rfl, restrict_sub h]
  by_cases hi : Q i
  · simp only [hi, if_true, restrict, h i hi]
    rw [div_div_div_cancel_right₀ hm.ne']
  · simp [hi]

omit [Fintype V] in
lemma cap_mass (h : Cap R μ row) (T : Finset V) :
    mass μ (fun x => T ⊆ row x) ≤ (R ^ T.card)⁻¹ := by
  convert h.cap T using 1
  exact sum_congr rfl fun i _ => by by_cases h : T ⊆ row i <;> simp [h]

omit [Fintype V] in
lemma cap_of_mass (hn : ∀ i, 0 ≤ μ i)
    (h : ∀ T : Finset V, mass μ (fun x => T ⊆ row x) ≤ (R ^ T.card)⁻¹) : Cap R μ row := by
  refine ⟨hn, fun T => ?_⟩
  convert h T using 1
  exact sum_congr rfl fun i _ => by by_cases h : T ⊆ row i <;> simp [h]

omit [Fintype V] in
lemma cap_restrict (h : Cap R μ row) (hR : 0 < R) (hA : 0 < A) (ha : A ≤ 1)
    (hm : A ≤ mass μ P) : Cap (R*A) (restrict μ P) row := by
  have hm' := hA.trans_le hm
  refine cap_of_mass (restrict_nn h.nn _) fun T => ?_
  by_cases ht : T = ∅
  · simpa [ht,mass] using (restrict_sum hm').le
  rw [restrict_mass, div_le_iff₀ hm']
  refine (mass_subset h.nn (Q := fun x => T ⊆ row x) (fun _ _ h => h.2)).trans
    ((cap_mass h T).trans ?_)
  rw [← div_eq_inv_mul, le_div_iff₀ (by positivity), mul_pow, ← mul_assoc,
    inv_mul_cancel₀ (by positivity), one_mul]
  have hc : 1 ≤ T.card := card_pos.mpr (nonempty_iff_ne_empty.mpr ht)
  exact (pow_le_pow_of_le_one hA.le ha hc).trans (by simpa)

def rest (row : X → Finset V) (T : Finset V) (i : X) := row i \ T

structure Group (μ : X → ℝ) (row : X → Finset V) (A : ℝ) (G : X → Prop) (T : Finset V) : Prop where
  pos : 0 < mass μ G
  common : ∀ i, G i → T ⊆ row i
  cap : Cap A (restrict μ G) (rest row T)

omit [Fintype V] in
lemma Group.upper {G : X → Prop} {T : Finset V} (h : Group μ row A G T)
    (hc : Cap R μ row) : mass μ G ≤ (R ^ T.card)⁻¹ :=
  (mass_subset hc.nn (fun i _ hi => h.common i hi)).trans (cap_mass hc _)

/-- Maximize the weighted mass of rows with a given set of pointers.
The maximizing group carries the conditional law of its original rows. -/
theorem maximize (hn : ∀ i, 0 ≤ μ i) (hp : 0 < mass μ P) (hA : 0 < A)
    (row : X → Finset V) :
    ∃ G T, Group μ row A G T ∧ (∀ i, G i → P i) ∧ mass μ P ≤ A^T.card * mass μ G := by
  let G (T : Finset V) (i : X) := P i ∧ T ⊆ row i
  let m (T : Finset V) := A^T.card * mass μ (G T)
  obtain ⟨T,_,ht⟩ := univ.exists_max_image m univ_nonempty
  have hh : mass μ P ≤ A^T.card * mass μ (G T) := by
    simpa [m,G] using ht ∅ (mem_univ _)
  have hg := pos_of_mul_pos_right (hp.trans_le hh) (by positivity)
  refine ⟨G T,T,⟨hg,fun i hi => hi.2,cap_of_mass (restrict_nn hn _) ?_⟩,fun i hi => hi.1,hh⟩
  intro U
  rw [restrict_mass, div_le_iff₀ hg, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  by_cases hd : Disjoint T U
  · have hm := ht (T ∪ U) (mem_univ _)
    unfold m at hm
    rw [card_union_of_disjoint hd, pow_add, mul_assoc] at hm
    have hu := le_of_mul_le_mul_left hm (by positivity)
    rw [mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_left (mass_subset hn ?_) (by positivity)) hu
    exact fun i _ hi => ⟨hi.1.1, union_subset hi.1.2 (hi.2.trans sdiff_subset)⟩
  · have hu (i : X) : ¬ U ⊆ rest row T i :=
      fun h => hd (subset_sdiff.mp h).2.symm
    simpa [mass,hu] using hg.le

end Frag
