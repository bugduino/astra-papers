import Grid
import Mathlib.Data.Fintype.Sum

/-!
Product of minima for height-two precedence constraints on a finite grid.
Upper labels are distinct. A lower label must be strictly smaller than
each of its upper neighbors. Different lower vertices are free to agree.
-/
namespace Study003.Orders
noncomputable section
open Classical Finset

variable {L U : Type} [Fintype L] [Fintype U] {m : ℕ}

def twoLevels (E : L → U → Prop) : L ⊕ U → L ⊕ U → Prop
  | .inl a, .inr b => E a b
  | _, _ => False

/-- The extra candidate m gives an isolated lower vertex m choices. -/
def cutoff (E : L → U → Prop) (y : U → Fin m) (a : L) : ℕ :=
  (insert m ((univ.filter (E a)).image fun b => (y b).val)).min' (by simp)

omit [Fintype L] in
theorem below_cutoff (E : L → U → Prop) (y : U → Fin m) (a : L) (i : ℕ) :
    i < cutoff E y a ↔ i < m ∧ ∀ b, E a b → i < (y b).val := by
  simp [cutoff,lt_min'_iff]

def upperGrid (E : L → U → Prop) (m : ℕ) :=
  (grid (twoLevels E) m).filter fun z => Function.Injective (fun b => z (.inr b))

abbrev Choices (E : L → U → Prop) (m : ℕ) :=
  Σ y : {f : U → Fin m // Function.Injective f}, (a : L) → Fin (cutoff E y.val a)

omit [Fintype L] [Fintype U] in
private theorem in_grid {A : Type} [Fintype A] {R : A → A → Prop} {x : A → Fin m}
    (h : ∀ a b, R a b → x a < x b) : x ∈ grid R m :=
  mem_filter.mpr ⟨mem_univ _,h⟩

def combine (E : L → U → Prop) (m : ℕ) :
    Choices E m → ↥(upperGrid E m)
  | ⟨y,x⟩ =>
    let h (a : L) := (below_cutoff E y.val a _).mp (x a).isLt
    ⟨Sum.elim (fun a => ⟨(x a).val,(h a).1⟩) y.val,mem_filter.mpr
      ⟨in_grid (by
        rintro (a|a) (b|b) e
        · exact False.elim e
        · exact (h a).2 b e
        · exact False.elim e
        · exact False.elim e),y.property⟩⟩

theorem combine_bijective (E : L → U → Prop) (m : ℕ) :
    Function.Bijective (combine E m) := by
  constructor
  · rintro ⟨y,x⟩ ⟨v,u⟩ he
    have eq : y = v := Subtype.ext (funext fun b => congrFun (congrArg Subtype.val he) (.inr b))
    subst v
    have eqx : x = u := by
      funext a
      have e := congrFun (congrArg Subtype.val he) (.inl a)
      exact Fin.ext (congrArg (@Fin.val m) e)
    rw [eqx]
  · rintro ⟨z,hz⟩
    obtain ⟨ord,inj⟩ := mem_filter.mp hz
    let y : {f : U → Fin m // Function.Injective f} := ⟨fun b => z (.inr b),inj⟩
    have hb (a : L) : (z (.inl a)).val < cutoff E y.val a := by
      apply (below_cutoff _ _ _ _).mpr
      exact ⟨(z (.inl a)).isLt,fun b e => (mem_filter.mp ord).2 (.inl a) (.inr b) e⟩
    refine ⟨⟨y,fun a => ⟨(z (.inl a)).val,hb a⟩⟩,Subtype.ext ?_⟩
    funext t
    cases t <;> rfl

theorem product_of_minima (E : L → U → Prop) (m : ℕ) :
    (upperGrid E m).card =
      ∑ y : {f : U → Fin m // Function.Injective f}, ∏ a : L, cutoff E y.val a := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (Equiv.ofBijective _ (combine_bijective E m)),
    Fintype.card_sigma]
  simp [Fintype.card_pi]

theorem two_level_bounds (E : L → U → Prop) (m : ℕ) :
    let n := Fintype.card (L ⊕ U)
    let target := m.choose n * Fintype.card (Ext (twoLevels E) n)
    let W := ∑ y : {f : U → Fin m // Function.Injective f}, ∏ a : L, cutoff E y.val a
    target ≤ W ∧ W ≤ target + n^2 * m^(n-1) := by
  dsimp only
  rw [← product_of_minima]
  apply grid_bounds _ _ _ (filter_subset _ _)
  intro x hx
  obtain ⟨ord,inj⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨ord, fun _ _ h => Sum.inr.inj (inj h)⟩

#print axioms product_of_minima
#print axioms two_level_bounds

end
end Study003.Orders
