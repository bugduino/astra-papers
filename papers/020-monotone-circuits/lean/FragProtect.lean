import FragRetained

/-! Common row extraction for the DAG and matching preparations.
Instead of listing successive extracted groups, maximize on the rows that
belong to no qualifying group. A large remainder would itself supply
another qualifying group. -/
noncomputable section
namespace Frag
open Finset
open scoped Classical
variable {V X : Type*} [Fintype V] [DecidableEq V] [Fintype X] {μ f : X → ℝ}
  {row : X → Finset V} {R A B t : ℝ} {N L k l : ℕ} {S G H : X → Prop}
  {I T F : Finset V}

/-- A group in the original row set S, protected against the forbidden
positions T. Z is the allowed region for the common pointers. -/
def Win (μ : X → ℝ) (row : X → Finset V) (f : X → ℝ) (S : X → Prop)
    (x : X) (T : Finset V) (A : ℝ) (k : ℕ) (Z : Finset V) :=
  ∃ H C, Group μ row A H C ∧ C.card ≤ k ∧ C ⊆ Z ∧
    ∀ y, H y → S y ∧ f y ≤ f x ∧ Disjoint (rest row C y) T

omit [Fintype V] in
lemma win_mono {x : X} {Z Z' : Finset V} (h : Win μ row f S x T A k Z)
    (hs : Z ⊆ Z') : Win μ row f S x T A k Z' := by
  obtain ⟨H,C,hg,hc,hz,hy⟩ := h
  exact ⟨H,C,hg,hc,hz.trans hs,hy⟩

/-- An elementary way to enforce a bound on the number of fixed positions
without logarithms: t*(R/A)^(k+1)>1 suffices. -/
def Budget (R A t : ℝ) (k : ℕ) := 1 < t * (R/A)^(k+1)

omit [Fintype V] in
lemma group_size (hc : Cap R μ row) (h : Group μ row A H I)
    (ht : t ≤ A^I.card * mass μ H) (hA : 0 < A) (ha : A ≤ R) (ht0 : 0 < t)
    (hk : Budget R A t k) : I.card ≤ k := by
  have hR := hA.trans_le ha
  have hh : t * (R/A)^I.card ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right ht (by positivity)) ?_
    have hp := mul_le_mul_of_nonneg_left (h.upper hc) (by positivity : 0 ≤ A^I.card)
    refine le_trans (mul_le_mul_of_nonneg_right hp (by positivity)) ?_
    rw [div_pow]
    exact le_of_eq (by field_simp)
  by_contra! hbig
  have hr := pow_le_pow_right₀ ((one_le_div hA).mpr ha) hbig
  exact (not_le_of_gt hk) ((mul_le_mul_of_nonneg_left hr ht0.le).trans hh)

omit [Fintype V] in
lemma lift_group {P : Finset V} (hg : Group μ row B G I)
    (hh : Group (restrict μ G) (rest (rest row I) F) A H P)
    (hsub : ∀ i, H i → G i) (hf : ∀ i, H i → F ⊆ rest row I i) :
    Group μ row A H (I ∪ F ∪ P) := by
  have he : rest row (I ∪ F ∪ P) = rest (rest (rest row I) F) P := by
    funext x
    ext v
    simp [rest,not_or,and_assoc]
  have hp := hh.pos
  rw [restrict_sub hsub] at hp
  refine ⟨pos_of_mul_pos_left (by simpa [div_eq_mul_inv] using hp)
    (inv_nonneg.mpr hg.pos.le), ?_, ?_⟩
  · intro i hi
    exact union_subset (union_subset (hg.common i (hsub _ hi)) ((hf i hi).trans sdiff_subset))
      (((hh.common i hi).trans sdiff_subset).trans sdiff_subset)
  · rw [he, ← restrict_restrict hg.pos hsub]
    exact hh.cap

/-- A remainder for one specified intersection F. -/
def miss (μ : X → ℝ) (row : X → Finset V) (f : X → ℝ) (S G : X → Prop)
    (x : X) (I T : Finset V) (A : ℝ) (k : ℕ) (F : Finset V) (y : X) :=
  G y ∧ f y ≤ f x ∧ rest row I y ∩ T = F ∧ ¬ Win μ row f S x T A k (row y)

lemma miss_bound (hn : ∀ i, 0 ≤ μ i) (hg : Group μ row B G I) (hs : ∀ i, G i → S i)
    (hA : 0 < A) (hab : A ≤ B) (ht : 0 < t) (hk : Budget B A t l)
    (hsize : I.card + L + l ≤ k) (hF : F.card ≤ L) (x : X) (T : Finset V) :
    mass (restrict μ G) (miss μ row f S G x I T A k F) ≤ t := by
  by_contra! hbig
  obtain ⟨H,P,hh,hsub,hlo⟩ := maximize (restrict_nn hn G) (ht.trans hbig) hA
    (rest (rest row I) F)
  have hc : Cap B (restrict μ G) (rest (rest row I) F) := hg.cap.shrink fun i _ => sdiff_subset
  have hp := group_size hc hh (hbig.le.trans hlo) hA hab ht hk
  have hf (i : X) (hi : H i) : F ⊆ rest row I i := by
    rw [← (hsub i hi).2.2.1]
    exact inter_subset_left
  have hgroup := lift_group hg hh (fun i hi => (hsub _ hi).1) hf
  obtain ⟨y,_,hy⟩ := mass_pos hgroup.pos
  refine (hsub y hy).2.2.2 ⟨H,I ∪ F ∪ P,hgroup,?_,hgroup.common y hy,?_⟩
  · exact (card_union_le _ _).trans ((Nat.add_le_add (card_union_le _ _) hp).trans (by omega))
  intro i hi
  obtain ⟨hgi,hfx,he,_⟩ := hsub i hi
  refine ⟨hs i hgi,hfx,disjoint_left.mpr ?_⟩
  intro v hv hT
  obtain ⟨hr,hnv⟩ := mem_sdiff.mp hv
  have hi' : v ∈ rest row I i := mem_sdiff.mpr
    ⟨hr,fun h => hnv (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl h))))⟩
  have hF' : v ∈ F := he ▸ mem_inter.mpr ⟨hi',hT⟩
  exact hnv (mem_union.mpr (Or.inl (mem_union.mpr (Or.inr hF'))))

def remainder (μ : X → ℝ) (row : X → Finset V) (f : X → ℝ) (S G : X → Prop)
    (x : X) (I T : Finset V) (A : ℝ) (k L : ℕ) (y : X) :=
  ∃ F, F.card ≤ L ∧ miss μ row f S G x I T A k F y

lemma remainder_bound (hn : ∀ i, 0 ≤ μ i) (hg : Group μ row B G I) (hs : ∀ i, G i → S i)
    (hA : 0 < A) (hab : A ≤ B) (hN : 2 ≤ N) (hnv : Fintype.card V ≤ N)
    (hk : Budget B A (cut N (22*L)) l)
    (hsize : I.card + L + l ≤ k) (x : X) (T : Finset V) :
    mass (restrict μ G) (remainder μ row f S G x I T A k L) ≤ cut N (20*L) := by
  refine le_trans (mass_cover (restrict_nn hn G) (small V L) (miss μ row f S G x I T A k) ?_) ?_
  · rintro y _ ⟨F,hF,h⟩
    exact ⟨F,(mem_small _).mpr hF,h⟩
  · refine le_trans (sum_le_sum (g := fun _ => cut N (22*L)) fun F hF =>
      miss_bound hn hg hs hA hab (cut_pos hN _) hk hsize ((mem_small _).mp hF) x T) ?_
    rw [sum_const, nsmul_eq_mul, show 22*L = 2*L+20*L by omega]
    exact count_cut hN hnv L _

end Frag
