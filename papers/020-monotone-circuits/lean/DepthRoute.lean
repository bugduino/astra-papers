import DepthProtocol
import Triangle

/-! A deterministic sequence of queries, parametrized by what must be
shown after the sequence. The last argument charges even temporary
queries. Known answers may be reused without disturbing the record. -/
noncomputable section
namespace Comparison.Depth
open Finset
open scoped Classical

variable {I B A : Type} [DecidableEq I]

inductive Route (P : Finset I → (I → B) → ℕ → Prop) :
    Finset I → (I → B) → ℕ → Prop
 | done {p z n} (h : P p z n) : Route P p z n
 | ask {p z n} (i : I) (fresh : i ∉ p)
     (next : ∀ b, Route P (insert i p) (Function.update z i b) (n+1)) :
     Route P p z n
 | tick {p z n} (next : Route P p z (n+1)) : Route P p z n

namespace Route
variable {P Q : Finset I → (I → B) → ℕ → Prop} {p : Finset I} {z : I → B} {n : ℕ}

theorem bind (h : Route P p z n) (k : ∀ q w l, P q w l → Route Q q w l) :
    Route Q p z n := by
  induction h with
  | done hh => exact k _ _ _ hh
  | ask i hi _ ih => exact .ask i hi ih
  | tick _ ih => exact .tick ih

theorem batch (F : Finset I)
    (h : ∀ w, Agrees p z w → Route P (p ∪ F) w (n + F.card)) :
    Route P p z n := by
  induction F using Finset.induction_on generalizing p z n with
  | empty => simpa using h z (fun _ _ => rfl)
  | @insert i F hi ih =>
    rw [card_insert_of_not_mem hi,union_insert,← insert_union] at h
    by_cases hip : i ∈ p
    · rw [insert_eq_of_mem hip] at h
      exact .tick (ih (fun w hw => by rw [show n+1+F.card = n+(F.card+1) by omega]; exact h w hw))
    refine .ask i hip ?_
    intro b
    apply ih
    intro w hw
    rw [show n+1+F.card = n+(F.card+1) by omega]
    apply h
    intro j hj
    have hne : j ≠ i := fun h => hip (h ▸ hj)
    simpa [hne] using hw j (mem_insert_of_mem hj)

/-- Convert a bounded strategy to an actual width-game continuation.
Terminal positions may erase any subset of the recorded coordinates. -/
theorem to_win {R : (I → B) → A → Prop} {s : ℕ} (h : Route P p z n)
    (k : ∀ q w l, P q w l → Win R s q w) : Win R s p z := by
  induction h with
  | done hh => exact k _ _ _ hh
  | ask i hi _ ih => exact .ask i hi ih
  | tick _ ih => exact ih

/-- Convert the strategy to a decision tree. A terminal continuation
may require agreement on only a subset of the known answers. -/
theorem to_tree [Fintype B] [Nonempty B] {R : (I → B) → A → Prop} {α β : ℝ}
    (h : Route P p z n) (hp : 0 ≤ α)
    (k : ∀ q w l, P q w l → ∃ D : Query I B A,
      α * (l + (D.cost : ℝ)) ≤ β ∧ ∀ u, Agrees q w u → R u (D.run u)) :
    ∃ D : Query I B A, α * (n + (D.cost : ℝ)) ≤ β ∧
      ∀ u, Agrees p z u → R u (D.run u) := by
  induction h with
  | done hh => exact k _ _ _ hh
  | @ask p z n i hi _ ih =>
    choose D hD using ih
    refine ⟨.ask i D,?_,?_⟩
    · obtain ⟨b,hb,hmax⟩ := univ.exists_max_image (fun b => (D b).cost) univ_nonempty
      have hh := Finset.sup_le hmax
      rw [Query.cost]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hp) (hD b).1
      push_cast
      linarith [Nat.cast_le (α := ℝ) |>.mpr hh]
    · intro u hu
      rw [Query.run]
      apply (hD (u i)).2
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simp
      · have hne : j ≠ i := fun h => hi (h ▸ hj)
        simpa [hne] using hu j hj
  | tick _ ih =>
    obtain ⟨D,hD,he⟩ := ih
    refine ⟨D,le_trans (mul_le_mul_of_nonneg_left ?_ hp) hD,he⟩
    push_cast
    linarith

end Route

end Comparison.Depth
