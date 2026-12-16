import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Orders
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset

/-!
A finite counting route to the order-polytope step. Distinct grid
assignments have exactly one order type. Assignments with ties are
bounded by counting pairs of equal coordinates.
-/

namespace Study003.Orders
noncomputable section
open Classical Finset

variable {α : Type} [Fintype α] {m : ℕ} {R : α → α → Prop}

abbrev Palette (n m : ℕ) := ↥(powersetCard n (univ : Finset (Fin m)))

def grid (R : α → α → Prop) (m : ℕ) :=
  univ.filter (fun x : α → Fin m => ∀ a b, R a b → x a < x b)

def distinct (R : α → α → Prop) (m : ℕ) :=
  (grid R m).filter Function.Injective

def paint (R : α → α → Prop) (m : ℕ) :
    Palette (Fintype.card α) m × Ext R (Fintype.card α) → ↥(distinct R m)
  | ⟨s,e⟩ =>
    let f := s.val.orderEmbOfFin (mem_powersetCard.mp s.property).2
    ⟨fun a => f (e.val a),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun a b h =>
       f.strictMono (e.property a b h)⟩,f.injective.comp e.val.injective⟩⟩

theorem paint_values (s : Palette (Fintype.card α) m) (e : Ext R (Fintype.card α)) :
    univ.image (paint R m (s,e)).val = s.val := by
  let f := s.val.orderEmbOfFin (mem_powersetCard.mp s.property).2
  change univ.image (f ∘ e.val) = _
  have hu : univ.image e.val = univ := by
    ext j
    exact iff_of_true (mem_image.mpr ⟨e.val.symm j,mem_univ _,e.val.apply_symm_apply j⟩) (mem_univ _)
  rw [← image_image,hu]
  have hr : Set.range f = (s.val : Set (Fin m)) :=
    range_orderEmbOfFin s.val (mem_powersetCard.mp s.property).2
  ext j
  change _ ↔ j ∈ (s.val : Set (Fin m))
  rw [← hr]
  simp [Set.mem_range]

theorem paint_bijective (R : α → α → Prop) (m : ℕ) :
    Function.Bijective (paint R m) := by
  constructor
  · rintro ⟨s,e⟩ ⟨t,f⟩ h
    have eq : s = t := by
      apply Subtype.ext
      rw [← paint_values s e,h,paint_values]
    subst t
    have eqe : e = f := by
      apply Subtype.ext
      apply Equiv.ext
      intro a
      exact (s.val.orderEmbOfFin (mem_powersetCard.mp s.property).2).injective
        (congrFun (congrArg Subtype.val h) a)
    rw [eqe]
  · rintro ⟨x,hx⟩
    obtain ⟨ord,inj⟩ := mem_filter.mp hx
    let s := univ.image x
    have card : s.card = Fintype.card α := (card_image_of_injective _ inj).trans card_univ
    let t : Palette (Fintype.card α) m := ⟨s,mem_powersetCard.mpr ⟨subset_univ _,card⟩⟩
    let f : α → ↥s := fun a => ⟨x a,mem_image_of_mem x (mem_univ _)⟩
    have hf : Function.Bijective f := by
      rw [Fintype.bijective_iff_injective_and_card,Fintype.card_coe,card]
      exact ⟨fun _ _ h => inj (congrArg Subtype.val h),rfl⟩
    let e := (Equiv.ofBijective f hf).trans (s.orderIsoOfFin card).symm.toEquiv
    have eq (a : α) : s.orderEmbOfFin card (e a) = x a := by
      rw [← coe_orderIsoOfFin_apply]
      exact congrArg Subtype.val ((s.orderIsoOfFin card).apply_symm_apply (f a))
    have valid : ∀ a b, R a b → e a < e b := by
      intro a b h
      rw [← (s.orderEmbOfFin card).lt_iff_lt,eq,eq]
      exact (mem_filter.mp ord).2 a b h
    exact ⟨(t,⟨e,valid⟩),Subtype.ext (funext eq)⟩

theorem distinct_count (R : α → α → Prop) (m : ℕ) :
    (distinct R m).card =
      m.choose (Fintype.card α) * Fintype.card (Ext R (Fintype.card α)) := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (Equiv.ofBijective _ (paint_bijective R m)),
    Fintype.card_prod, Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]


def tie (m : ℕ) (p : α × α) : Finset (α → Fin m) :=
  univ.filter (fun x => p.1 ≠ p.2 ∧ x p.1 = x p.2)

private theorem tie_count (m : ℕ) (p : α × α) :
    (tie m p).card ≤ m ^ (Fintype.card α - 1) := by
  let f : ↥(tie m p) → ({a // a ≠ p.1} → Fin m) := fun x a => x.val a
  have inj : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    funext a
    by_cases h : a = p.1
    · obtain ⟨hne,hx⟩ := (mem_filter.mp x.property).2
      have hy := (mem_filter.mp y.property).2.2
      rw [h,hx,hy]
      exact congrFun he ⟨p.2,hne.symm⟩
    · exact congrFun he ⟨a,h⟩
  have ct : Fintype.card {a // a ≠ p.1} = Fintype.card α - 1 := by
    rw [Fintype.card_subtype_compl (fun a => a = p.1)]
    simp
  simpa [Fintype.card_fun,ct] using Fintype.card_le_of_injective f inj

/-- This also applies if ties are forbidden only on selected pairs.
Taking S between the two extremes changes at most the error term. -/
theorem grid_bounds (R : α → α → Prop) (m : ℕ) {S : Finset (α → Fin m)}
    (lo : distinct R m ⊆ S) (hi : S ⊆ grid R m) :
    let n := Fintype.card α
    let N := m.choose n * Fintype.card (Ext R n)
    N ≤ S.card ∧ S.card ≤ N + n^2 * m^(n-1) := by
  dsimp only
  rw [← distinct_count]
  have sub : S ⊆ distinct R m ∪ univ.biUnion (tie (α := α) m) := by
    intro x hx
    by_cases h : Function.Injective x
    · exact mem_union_left _ (mem_filter.mpr ⟨hi hx,h⟩)
    · unfold Function.Injective at h
      push_neg at h
      obtain ⟨a,b,he,hne⟩ := h
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨(a,b),mem_univ _,mem_filter.mpr ⟨mem_univ _,hne,he⟩⟩)
  refine ⟨card_le_card lo,(card_le_card sub).trans ((card_union_le _ _).trans ?_)⟩
  apply Nat.add_le_add_left
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _p : α × α, m^(Fintype.card α - 1) := sum_le_sum fun p _ => tie_count m p
    _ = _ := by simp [sq,Fintype.card_prod]

#print axioms distinct_count
#print axioms grid_bounds

end
end Study003.Orders
