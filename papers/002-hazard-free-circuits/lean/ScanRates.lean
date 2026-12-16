import FieldAllowance

/-! Relate the price of an actual computation to a coarser counter.
For a first-hit search the relation preserves the stopping position. -/
namespace Hazard.Build.Costed.Rates
open BinaryField.Scan Resolver Fast Recolor
variable {A B K J : Type} {b c : ℕ}

def Le (c : ℕ) (u v : Job A) := u.out = v.out ∧ u.cost ≤ v.cost*c

theorem unit {a : ℕ} (hc : 1 ≤ c) : a ≤ a*c := Nat.le_mul_of_pos_right _ hc

theorem plus {x y r s : ℕ} (a : x ≤ r*c) (b : y ≤ s*c) : x+y ≤ (r+s)*c := by
  rw [add_mul]; exact Nat.add_le_add a b

theorem all_le (hc : 1 ≤ c) (f g : A → Job Bool) (xs : List A) (h : ∀ i, Le c (f i) (g i)) :
    Le c (testAll f xs) (testAll g xs) := by
  induction xs with
  | nil => exact ⟨rfl,unit hc⟩
  | cons a xs ih =>
    rw [testAll,testAll]
    exact ⟨congrArg₂ (· && ·) (h a).1 ih.1,plus (plus (h a).2 ih.2) (unit hc)⟩

theorem hit_le (hc : 1 ≤ c) (f g : A → Job Bool) (xs : List A) (h : ∀ i, Le c (f i) (g i)) :
    Le c (firstHit f xs) (firstHit g xs) := by
  induction xs with
  | nil => exact ⟨rfl,unit hc⟩
  | cons a xs ih =>
    rw [firstHit,firstHit,(h a).1]
    split
    · exact ⟨rfl,plus (h a).2 (unit hc)⟩
    · exact ⟨ih.1,plus (plus (h a).2 ih.2) (unit hc)⟩

theorem slot_le (hc : 1 ≤ c) (x : Fast.Report K b) (f g : Fin b → Coeffs K b → Job Bool)
    (h : ∀ i a, Le c (f i a) (g i a)) : Le c (entries x f) (entries x g) := by
  apply all_le hc
  intro i
  cases x i with
  | none => exact ⟨rfl,unit hc⟩
  | some a => exact h i a

theorem collect_le (hc : 1 ≤ c) (f g : A → Job B) (xs : List A)
    (h : ∀ i, Le c (f i) (g i)) : Le c (collect f xs) (collect g xs) := by
  induction xs with
  | nil => exact ⟨rfl,unit hc⟩
  | cons a xs ih =>
    rw [collect,collect]
    exact ⟨congrArg₂ List.cons (h a).1 ih.1,plus (plus (h a).2 ih.2) (unit hc)⟩

theorem fill_le (hc : 1 ≤ c) (xs : List A) (f g : A → Job B)
    (h : ∀ i, Le c (f i) (g i)) : Le c (fill xs f) (fill xs g) := by
  apply collect_le hc
  intro i
  exact ⟨congrArg (Prod.mk i) (h i).1,plus (h i).2 (unit hc)⟩

structure Engine (K J : Type) where
  read : Expr K → Job K
  find : J → K → Job Color

structure Correct [Field K] [Evaluator K] (r : Engine K J)
    (maps : J → K → Color) (c : ℕ) : Prop where
  pos : 1 ≤ c
  read : ∀ a, (r.read a).out = Evaluator.read a ∧ (r.read a).cost ≤ a.size*c
  find : ∀ j k, (r.find j k).out = maps j k ∧ (r.find j k).cost ≤ c

end Hazard.Build.Costed.Rates
