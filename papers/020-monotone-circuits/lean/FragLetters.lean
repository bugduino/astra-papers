import FragAgreements
import SparseAlphabet
import SparseSharp

/-! Lifting an agreement-set distribution to an alphabet distribution.
The missing letters are filled independently from the b−1 alternatives. -/
noncomputable section
namespace Frag.Letters
open Sparse Finset
open scoped Classical
variable {V B A : Type} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
  [Fintype A] [DecidableEq A] [Nonempty A] {z : ℝ}

def fill (w : V → B) (g : V → A → B) (U : Finset V) (x : V → A) :=
  fun i => if i ∈ U then w i else g i (x i)

def uniform (V A : Type) [Fintype V] [DecidableEq V] [Fintype A] [Nonempty A] :=
  let P := Comparison.Law.uniform (V → A)
  Law.ofMass P.wt P.nn P.total

lemma uniform_cap (T : Finset V) (x : V → A) :
    (uniform V A).prob (fun y => ∀ i ∈ T, y i = x i) = ((Fintype.card A:ℝ)^T.card)⁻¹ := by
  refine Eq.trans ?_ (uniform_spec x T)
  unfold uniform Law.ofMass Law.prob
  dsimp only
  exact sum_congr rfl fun y _ => by by_cases h : ∀ i ∈ T, y i = x i <;> simp [h]

def words (μ : Law (Finset V)) (w : V → B) (g : V → A → B) :=
  μ.bind fun U => (uniform V A).map (fill w g U)

omit [Fintype B] [DecidableEq A] in
lemma agreement (μ : Law (Finset V)) (w : V → B) (g : V → A → B)
    (hn : ∀ i a, g i a ≠ w i) (D : Finset V → Prop) :
    ((words μ w g).map (Sparse.agrees w)).prob D = μ.prob D := by
  have he (U : Finset V) (x : V → A) : Sparse.agrees w (fill w g U x) = U := by
    ext i
    by_cases h : i ∈ U <;> simp [Sparse.agrees,fill,h,hn]
  change μ.E (fun U => (uniform V A).E (fun x =>
    if D (Sparse.agrees w (fill w g U x)) then 1 else 0)) = _
  simp only [he,Law.const,Law.prob]

def cylinders (μ : Law (Finset V)) (b z : ℝ) :=
  ∀ X Z, Disjoint X Z → μ.prob (cylinder id X Z) ≤ z^(X.card+Z.card)*b^Z.card

omit [Fintype B] in
lemma cap_of_cylinders {μ : Law (Finset V)} (w : V → B) (g : V → A → B)
    (hn : ∀ i a, g i a ≠ w i) (hi : ∀ i, Function.Injective (g i))
    (hc : cylinders μ (Fintype.card A) z) : Sparse.cap (words μ w g) z := by
  intro T a
  let X := T.filter (fun i => a i = w i)
  let Z := T.filter (fun i => a i ≠ w i)
  have hd : Disjoint X Z := disjoint_left.mpr fun _ h h' =>
    (mem_filter.mp h').2 (mem_filter.mp h).2
  have he : X.card + Z.card = T.card := filter_card_add_filter_neg_card_eq_card _
  let f (i : V) := if h : ∃ t, g i t = a i then Classical.choose h else Classical.arbitrary A
  have hf (i : V) (t : A) (ht : g i t = a i) : t = f i := by
    have hu : ∃ t, g i t = a i := ⟨t,ht⟩
    rw [show f i = Classical.choose hu by simp [f,hu]]
    exact hi i (ht.trans (Classical.choose_spec hu).symm)
  have hh (U : Finset V) (x : V → A) (h : ∀ i ∈ T, fill w g U x i = a i) :
      cylinder id X Z U ∧ ∀ i ∈ Z, x i = f i := by
    have hx (i : V) (hi : i ∈ Z) : i ∉ U := by
      obtain ⟨hi,ha⟩ := mem_filter.mp hi
      intro hi'
      exact ha (by simpa [fill,hi'] using (h i hi).symm)
    refine ⟨⟨?_,disjoint_left.mpr hx⟩,fun i hi => hf i _ ?_⟩
    · intro i hi
      obtain ⟨hi,ha⟩ := mem_filter.mp hi
      change i ∈ U
      by_contra hb
      exact hn i (x i) (by simpa [fill,hb] using (h i hi).trans ha)
    · simpa [fill,hx i hi] using h i (mem_filter.mp hi).1
  let c := ((Fintype.card A:ℝ)^Z.card)⁻¹
  calc
    _ ≤ μ.E (fun U => c * (if cylinder id X Z U then 1 else 0)) := by
      apply μ.mono
      intro U
      change (uniform V A).prob (fun x => ∀ i ∈ T, fill w g U x i = a i) ≤ _
      by_cases h : cylinder id X Z U
      · rw [if_pos h,mul_one]
        exact ((uniform V A).prob_mono fun x h => (hh _ _ h).2).trans_eq (uniform_cap Z f)
      · have hb (x : V → A) : ¬ ∀ i ∈ T, fill w g U x i = a i :=
          fun ha => h (hh U x ha).1
        simp [h,Law.prob,hb,Law.const]
    _ ≤ _ := by
      rw [μ.mul]
      have h := hc X Z hd
      rw [he] at h
      refine (mul_le_mul_of_nonneg_left h (by unfold c; positivity : 0 ≤ c)).trans (le_of_eq ?_)
      unfold c
      field_simp

omit [Fintype V] [DecidableEq V] [DecidableEq A] [Nonempty A] in
lemma alternatives (w : V → B) (h : Fintype.card A = Fintype.card B - 1) :
    ∃ g : V → A → B, (∀ i a, g i a ≠ w i) ∧ ∀ i, Function.Injective (g i) := by
  let e (i : V) : A ≃ ↥(univ.erase (w i)) := Fintype.equivOfCardEq
    (by rw [Fintype.card_coe,card_erase_of_mem (mem_univ _),card_univ,h])
  exact ⟨fun i a => e i a, fun i a => (mem_erase.mp (e i a).2).1,
    fun i a b hab => (e i).injective (Subtype.ext hab)⟩

theorem lift {μ : Law (Finset V)} (w : V → B) (hb : 2 ≤ Fintype.card B)
    (hc : cylinders μ ((Fintype.card B:ℝ)-1) z) :
    ∃ Y : Law (V → B), Sparse.cap Y z ∧ ∀ D, (Y.map (Sparse.agrees w)).prob D = μ.prob D := by
  let A := Fin (Fintype.card B - 1)
  haveI : Nonempty A := ⟨⟨0,by omega⟩⟩
  have h : Fintype.card A = Fintype.card B - 1 := Fintype.card_fin _
  obtain ⟨g,hn,hi⟩ := alternatives w h
  have h' : (Fintype.card A:ℝ) = (Fintype.card B:ℝ)-1 := by rw [h,Nat.cast_sub (by omega),Nat.cast_one]
  rw [← h'] at hc
  exact ⟨_,cap_of_cylinders w g hn hi hc,agreement μ w g hn⟩

end Frag.Letters
