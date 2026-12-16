import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith

/-!
The two comparisons in Study 003, directly on finite linear extensions.
A rank is zero-based. The leaf insertion slot ranges from 0 through
the rank of its specified upper neighbor, inclusive. No probabilities
on continuous coordinates are used here.
-/
namespace Study003.Orders
noncomputable section
open Classical

variable {α : Type} {n : ℕ} {R : α → α → Prop}

/-- Bijections to ranks respecting all given precedence edges. -/
def Ext (R : α → α → Prop) (n : ℕ) :=
  {e : α ≃ Fin n // ∀ i j, R i j → e i < e j}

instance [Fintype α] : Fintype (Ext R n) :=
  Fintype.ofInjective (fun e : Ext R n => fun x => e.val x)
    (fun _ _ h => Subtype.ext (Equiv.ext (congrFun h)))

/-- The extra vertex is none, with the single outgoing edge to p. -/
def leaf (R : α → α → Prop) (p : α) : Option α → Option α → Prop
  | none, some j => p = j
  | some i, some j => R i j
  | _, _ => False

def insertAt (e : α ≃ Fin n) (i : Fin (n+1)) : Option α ≃ Fin (n+1) :=
  (Equiv.optionCongr e).trans (finSuccEquiv' i).symm

@[simp] theorem at_none (e : α ≃ Fin n) (i : Fin (n+1)) : insertAt e i none = i :=
  finSuccEquiv'_symm_none i

@[simp] theorem at_some (e : α ≃ Fin n) (i : Fin (n+1)) (x : α) :
    insertAt e i (some x) = i.succAbove (e x) := finSuccEquiv'_symm_some _ _

theorem decompose (f : Option α ≃ Fin (n+1)) :
    ∃ e : α ≃ Fin n, insertAt e (f none) = f := by
  let g := f.trans (finSuccEquiv' (f none))
  have gn : g none = none := finSuccEquiv'_at _
  refine ⟨g.removeNone, ?_⟩
  apply Equiv.ext
  rintro (_|x)
  · exact at_none _ _
  · have gs : ∃ i, g (some x) = some i := by
      cases h : g (some x) with
      | none => exact (Option.some_ne_none _ (g.injective (h.trans gn.symm))).elim
      | some i => exact ⟨i,rfl⟩
    change (finSuccEquiv' (f none)).symm (some (g.removeNone x)) = f (some x)
    rw [Equiv.removeNone_some g gs]
    exact (finSuccEquiv' (f none)).symm_apply_apply _

abbrev Slots (R : α → α → Prop) (n : ℕ) (p : α) :=
  Σ e : Ext R n, Fin ((e.val p).val + 1)

def add (p : α) : Slots R n p → Ext (leaf R p) (n+1) := fun ⟨e,j⟩ =>
  let i : Fin (n+1) := ⟨j.val, by have := (e.val p).isLt; omega⟩
  ⟨insertAt e.val i, by
    rintro (_|x) (_|y) h
    · exact False.elim h
    · change p = y at h
      subst y
      rw [at_none,at_some,Fin.lt_succAbove_iff_le_castSucc]
      exact Nat.le_of_lt_succ j.isLt
    · exact False.elim h
    · rw [at_some,at_some,Fin.succAbove_lt_succAbove_iff]
      exact e.property _ _ h⟩

theorem add_bijective (p : α) : Function.Bijective (add (R := R) (n := n) p) := by
  constructor
  · rintro ⟨e,j⟩ ⟨e',j'⟩ he
    let i : Fin (n+1) := ⟨j.val, by have := (e.val p).isLt; omega⟩
    let i' : Fin (n+1) := ⟨j'.val, by have := (e'.val p).isLt; omega⟩
    have eq : insertAt e.val i = insertAt e'.val i' := congrArg Subtype.val he
    have ji := DFunLike.congr_fun eq none
    rw [at_none,at_none] at ji
    have eqv : e = e' := by
      apply Subtype.ext
      apply Equiv.ext
      intro x
      have ex := DFunLike.congr_fun eq (some x)
      rwa [at_some, at_some, ji, Fin.succAbove_right_inj] at ex
    subst e'
    have h : j = j' := Fin.ext (congrArg (@Fin.val (n+1)) ji)
    subst j'
    rfl
  · rintro ⟨f,hf⟩
    obtain ⟨e,h⟩ := decompose f
    let i := f none
    have order : ∀ a b, R a b → e a < e b := by
      intro a b hab
      have le := hf (some a) (some b) hab
      change insertAt e i = f at h
      rw [← h,at_some,at_some,Fin.succAbove_lt_succAbove_iff] at le
      exact le
    have before : i < i.succAbove (e p) := by
      have le := hf none (some p) (by exact rfl)
      change insertAt e i = f at h
      rw [← h,at_none,at_some] at le
      exact le
    have ix : i.val ≤ (e p).val := (Fin.lt_succAbove_iff_le_castSucc i _).mp before
    exact ⟨⟨⟨e,order⟩,⟨i.val,Nat.lt_succ_of_le ix⟩⟩, Subtype.ext h⟩

variable [Fintype α]

theorem leaf_count (R : α → α → Prop) (n : ℕ) (p : α) :
    Fintype.card (Ext (leaf R p) (n+1)) = ∑ e : Ext R n, ((e.val p).val + 1) := by
  rw [← Fintype.card_congr (Equiv.ofBijective _ (add_bijective p)), Fintype.card_sigma]
  simp

/-- The order on the original vertices can be completely arbitrary.
The two distinguished vertices are the targets of the two alternative leaves. -/
theorem leaf_difference (R : α → α → Prop) (p₀ p₁ : α) :
    let n := Fintype.card α
    (Fintype.card (Ext (leaf R p₁) (n+1)) : ℤ) - Fintype.card (Ext (leaf R p₀) (n+1)) =
      ∑ e : Ext R n, (((e.val p₁).val : ℤ) - (e.val p₀).val) := by
  dsimp only
  rw [leaf_count, leaf_count]
  push_cast
  simp [Finset.sum_sub_distrib,Finset.sum_add_distrib,Nat.cast_sum]

def beforeCount (R : α → α → Prop) (p q : α) : ℕ :=
  (Finset.univ.filter fun e : Ext R (Fintype.card α) => e.val p < e.val q).card

theorem partition (R : α → α → Prop) {p q : α} (hp : p ≠ q) :
    beforeCount R p q + beforeCount R q p = Fintype.card (Ext R (Fintype.card α)) := by
  let S := (Finset.univ : Finset (Ext R (Fintype.card α)))
  have eq : S.filter (fun e => e.val q < e.val p) =
      S.filter (fun e => ¬ e.val p < e.val q) := by
    ext e
    have ne := e.val.injective.ne hp
    simp only [Finset.mem_filter, not_lt]
    exact and_congr_right fun _ => ⟨le_of_lt,fun le => lt_of_le_of_ne le ne.symm⟩
  unfold beforeCount
  rw [eq]
  exact (Finset.filter_card_add_filter_neg_card_eq_card _).trans Finset.card_univ

def prob (R : α → α → Prop) (p q : α) : ℝ :=
  (beforeCount R p q : ℝ) / Fintype.card (Ext R (Fintype.card α))

theorem probability_tests (R : α → α → Prop) {p q : α} (hp : p ≠ q)
    (ne : Nonempty (Ext R (Fintype.card α))) :
    (prob R p q = 1/2 ↔ beforeCount R p q = beforeCount R q p) ∧
    (prob R p q > 1/2 ↔ beforeCount R p q > beforeCount R q p) := by
  have pos : 0 < (Fintype.card (Ext R (Fintype.card α)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have h : (beforeCount R p q : ℝ) + beforeCount R q p =
      Fintype.card (Ext R (Fintype.card α)) := by exact_mod_cast partition R hp
  have eq : beforeCount R p q = beforeCount R q p ↔
      (beforeCount R p q : ℝ) = beforeCount R q p := by norm_cast
  have gt : beforeCount R p q > beforeCount R q p ↔
      (beforeCount R p q : ℝ) > beforeCount R q p := by norm_cast
  rw [eq,gt,prob,div_eq_iff pos.ne',gt_iff_lt,lt_div_iff₀ pos]
  constructor <;> constructor <;> intro <;> linarith

#print axioms leaf_count
#print axioms leaf_difference
#print axioms probability_tests

end
end Study003.Orders
