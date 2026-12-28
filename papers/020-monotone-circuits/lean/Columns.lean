import PermSpread
import FragSmall

/-! Column groups for Sections 7 and 9. A partial labeling can be
specified as a set of ordered pairs. Counting these sets also allows
inconsistent specifications, which contribute zero bad mass. -/
noncomputable section
namespace Comparison
open Finset Frag
open scoped Classical
variable {V B : Type} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
  {A δ : ℝ} {k t N : ℕ}

def Pattern (A : ℝ) (P : Law (V → B)) (T : Finset V) :=
  ∀ C : Finset V, Disjoint C T → ∀ w : V → B,
    mass P.wt (fun y => ∀ i ∈ C, y i = w i) ≤ (A^C.card)⁻¹

def Fixed (P : Law (V → B)) (T : Finset V) (w : V → B) :=
  ∀ y, 0 < P.wt y → ∀ i ∈ T, y i = w i

def Certificate (S : (V → B) → Prop) (g : (V → B) → ℝ)
    (A : ℝ) (t : ℕ) (C : Finset V) (y : V → B) :=
  ∃ (T : Finset V) (P : Law (V → B)), C ⊆ T ∧ T.card ≤ t ∧ Fixed P T y ∧
    Pattern A P T ∧ Inside P (fun z => S z ∧ g y ≤ g z)

def record (C : Finset V) (y : V → B) := C.image fun i => (i,y i)

omit [Fintype V] [Fintype B] in
lemma card_record (C : Finset V) (y : V → B) : (record C y).card = C.card :=
  card_image_of_injective _ fun _ _ h => congrArg Prod.fst h

omit [Fintype B] in
lemma record_iff (C : Finset V) (y w : V → B) :
    record C w ⊆ pointers y ↔ ∀ i ∈ C, y i = w i := by
  simp [record,image_subset_iff,pointer_mem]

theorem cap_pattern {μ : (V → B) → ℝ} {I : Finset (V × B)} {T : Finset V}
    (h : Cap A μ (Frag.rest pointers I)) (hm : ∑ y, μ y = 1) (ht : I.image Prod.fst ⊆ T) :
    Pattern A ⟨μ,h.nn,hm⟩ T := by
  intro C hc w
  have hh := cap_mass h (record C w)
  rw [card_record] at hh
  refine le_trans (mass_subset h.nn ?_) hh
  intro y _ hy e he
  refine mem_sdiff.mpr ⟨(record_iff C y w).mpr hy he,?_⟩
  intro hi
  obtain ⟨i,hiC,rfl⟩ := mem_image.mp he
  exact disjoint_left.mp hc hiC (ht (mem_image_of_mem _ hi))

variable [Nonempty B]

theorem failed_certificate (S : (V → B) → Prop) (g : (V → B) → ℝ)
    (hA : 0 < A) (ha : A ≤ Fintype.card B) (hd : 0 < δ)
    (hb : Budget (Fintype.card B) A δ t) (C : Finset (V × B)) :
    mass (Law.uniform (V → B)).wt (fun y => S y ∧ C ⊆ pointers y ∧
      ¬ Certificate S g A (C.card+t) (C.image Prod.fst) y) ≤ δ := by
  let μ := (Law.uniform (V → B)).wt
  let P (y : V → B) := S y ∧ C ⊆ pointers y ∧
      ¬ Certificate S g A (C.card+t) (C.image Prod.fst) y
  have hc : Cap (Fintype.card B) μ pointers := pointer_cap
  by_contra! h
  change δ < mass μ P at h
  obtain ⟨G,I,hg,hs,hb'⟩ := maximize hc.nn (hd.trans h) hA pointers
  have hi := group_size hc hg (h.le.trans hb') hA ha hd hb
  obtain ⟨z,_,hz⟩ := mass_pos hg.pos
  obtain ⟨y,hy,hy'⟩ := (univ.filter G).exists_min_image g
    ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩⟩
  have hyG := (mem_filter.mp hy).2
  let T := C.image Prod.fst ∪ I.image Prod.fst
  let Q : Law (V → B) := ⟨restrict μ G,hg.cap.nn,restrict_sum hg.pos⟩
  apply (hs y hyG).2.2
  refine ⟨T,Q,subset_union_left,?_,?_,cap_pattern hg.cap Q.total subset_union_right,?_⟩
  · exact (card_union_le _ _).trans (Nat.add_le_add card_image_le (card_image_le.trans hi))
  · intro w hw i hT
    have hwG := (restrict_pos hc.nn hw).2
    rcases mem_union.mp hT with hT | hT
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp hT
      exact ((pointer_mem w p).mp ((hs w hwG).2.1 hp)).trans
        ((pointer_mem y p).mp ((hs y hyG).2.1 hp)).symm
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp hT
      exact ((pointer_mem w p).mp (hg.common w hwG hp)).trans
        ((pointer_mem y p).mp (hg.common y hyG hp)).symm
  · intro w hw
    have hwG := (restrict_pos hc.nn hw).2
    exact ⟨(hs w hwG).1,hy' w (mem_filter.mpr ⟨mem_univ _,hwG⟩)⟩

theorem prepare_columns (S : (V → B) → Prop) (g : (V → B) → ℝ)
    (hA : 0 < A) (ha : A ≤ Fintype.card B) (hd : 0 < δ)
    (hb : Budget (Fintype.card B) A δ t) (hN : 2 ≤ N)
    (hn : Fintype.card (V × B) ≤ N) (k : ℕ) :
    ∃ F, mass (Law.uniform (V → B)).wt F ≤ (N:ℝ)^(2*k)*δ ∧
      ∀ y, S y → ¬ F y → ∀ C : Finset V, C.card ≤ k → Certificate S g A (k+t) C y := by
  let bad (D : Finset (V × B)) (y : V → B) := S y ∧ D ⊆ pointers y ∧
      ¬ Certificate S g A (D.card+t) (D.image Prod.fst) y
  let F y := ∃ D ∈ small (V × B) k, bad D y
  refine ⟨F,?_,?_⟩
  · have hh := mass_cover (P := F) (Law.uniform _).nn (small _ k) bad (fun _ _ h => h)
    apply hh.trans
    have hi := sum_le_sum (s := small (V × B) k) fun D _ =>
      failed_certificate S g hA ha hd hb D
    rw [sum_const,nsmul_eq_mul] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast small_card hN hn k) hd.le)
  · intro y hS hf C hc
    let D := record C y
    have he : D.image Prod.fst = C := by simp [D,record,image_image,Function.comp_def]
    have hh : Certificate S g A (D.card+t) (D.image Prod.fst) y := by
      by_contra hn
      exact hf ⟨D,(mem_small _).mpr (by simpa [D,card_record] using hc),
        hS,(record_iff C y y).mpr (by simp),hn⟩
    rw [he,show D.card = C.card from card_record _ _] at hh
    obtain ⟨T,P,hc',ht,hs⟩ := hh
    exact ⟨T,P,hc',ht.trans (Nat.add_le_add_right hc _),hs⟩

end Comparison
