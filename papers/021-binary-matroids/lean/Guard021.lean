import Character021
import Invert021
import Groups021
import Average021

/-!
Guard scores for two families of binary characters.

On each retained row, all the nonempty characters in the truncation
are balanced over the columns. Removing the zero column can cost at most
one per character. The matroid and charged-cube cases achieve balance
by different translations of the column space.
-/

namespace Guard021
noncomputable section
open Finset StrictRank
open scoped Classical

variable {E B I : Type} [Fintype E] [Fintype B] [Fintype I]

/-- Every retained row has full score before deleting a column. -/
theorem guard (test : I → E → Bit) (tw : I → Word E B → Bit) (t : ℕ)
    (s D : Finset (Word E B))
    (hD : D = univ ∨ D = univ.filter (fun y => y ≠ 0))
    (orth : ∀ x ∈ s, ∀ T : Finset I, T.Nonempty → T.card ≤ t →
      (∑ y, chars test tw T x y) = 0) :
    (s.card : ℝ) * ((Fintype.card (Word E B) : ℝ) - (Groups021.ball I t).card) ≤
      score (walsh E B) (trunc (walsh E B) (chars test tw) (Groups021.ball I t))
        (prodM (ind s) (ind D)) := by
  let P := Groups021.ball I t
  have he : ∅ ∈ P := (Groups021.mem_ball _).mpr (by simp)
  have full (x) (hx : x ∈ s) :
      (∑ y, ∑ T ∈ P, chars test tw T x y) = (Fintype.card (Word E B) : ℝ) := by
    rw [sum_comm, sum_eq_single_of_mem ∅ he]
    · simp [chars]
    · intro T ht hn
      exact orth x hx T (nonempty_iff_ne_empty.mpr hn) ((Groups021.mem_ball _).mp ht)
  rw [score_eq, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro x hx
  rcases hD with rfl | rfl
  · rw [full x hx]
    exact sub_le_self _ (by positivity)
  · have hh := full x hx
    rw [← sum_erase_add _ _ (mem_univ (0 : Word E B))] at hh
    have hu := (trunc_bounds test tw P x 0).2
    rw [trunc_entry] at hu
    rw [filter_ne']
    exact sub_le_iff_le_add.mpr (hh.ge.trans (add_le_add_left ((le_abs_self _).trans hu) _))

private lemma shift_zero {X : Type} [Fintype X] [AddGroup X] (g : X → ℝ)
    (u : X) (h : ∀ y, g (y + u) = -g y) : (∑ y, g y) = 0 := by
  have e : (∑ y, g (y + u)) = ∑ y, g y := Equiv.sum_comp (Equiv.addRight u) g
  simp_rw [h] at e
  rw [sum_neg_distrib] at e
  linarith

section Matroid

def twist (i : E × B) (y : Word E B) : Bit := y i.1 i.2

def injectives (test : E × B → E → Bit) : Finset (Word E B) :=
  univ.filter (fun x => Function.Injective (fun y : Word E B =>
    fun i : E × B => check test twist i x y))

def nonzero (E B : Type) [Fintype E] [Fintype B] : Finset (Word E B) :=
  univ.filter (fun y => y ≠ 0)

theorem injectives_card (test : E × B → E → Bit) :
    Fintype.card (Word E B) ≤ 2 ^ Fintype.card E * (injectives test).card :=
  Invert021.injective_count test

private lemma matroid_orth (test : E × B → E → Bit) (x : Word E B)
    (hx : x ∈ injectives test) (T : Finset (E × B)) (hT : T.Nonempty) :
    (∑ y, chars test twist T x y) = 0 := by
  let F (y : Word E B) (i : E × B) := check test twist i x y
  have hb : Function.Bijective F := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨(mem_filter.mp hx).2, Fintype.card_congr (Equiv.curry E B Bit).symm⟩
  let f (z : E × B → Bit) := signBit (∑ i ∈ T, z i)
  have he : (∑ y, chars test twist T x y) = ∑ z, f z :=
    Equiv.sum_comp (Equiv.ofBijective F hb) f
  rw [he]
  obtain ⟨i,hi⟩ := hT
  let u (j : E × B) : Bit := if j = i then 1 else 0
  have hu : ∑ j ∈ T, u j = 1 := by simp [u, hi]
  apply shift_zero f u
  intro z
  simp [f, sum_add_distrib, hu, sign_mul]

theorem matroid_score (test : E × B → E → Bit) (t : ℕ) :
    ((injectives test).card : ℝ) *
      ((Fintype.card (Word E B) : ℝ) - (Groups021.ball (E × B) t).card) ≤
    score (walsh E B) (trunc (walsh E B) (chars test twist) (Groups021.ball (E × B) t))
      (prodM (ind (injectives test)) (ind (nonzero E B))) :=
  guard test twist t _ _ (.inr rfl) (fun x hx T hT _ => matroid_orth test x hx T hT)

end Matroid

section Cube

/-- Pin one fixed bit to one in each block. -/
def pinned (E : Type) [Fintype E] (j : B) : Finset (Word E B) :=
  univ.filter (fun x => ∀ e, x e j = 1)

/-- The original pinned bits suffice to restore a whole word. -/
theorem pinned_card (j : B) :
    Fintype.card (Word E B) ≤ 2 ^ Fintype.card E * (pinned E j).card := by
  let fixbit (x : Word E B) (e : E) (i : B) : Bit := if i = j then 1 else x e i
  have hfix (x : Word E B) : fixbit x ∈ pinned E j := by simp [pinned, fixbit]
  let save : Word E B → (E → Bit) × ↥(pinned E j) :=
    fun x => (fun e => x e j, ⟨fixbit x, hfix x⟩)
  have hi : Function.Injective save := by
    intro x y he
    funext e i
    by_cases h : i = j
    · subst i
      exact congrFun (congrArg Prod.fst he) e
    · have eq : fixbit x = fixbit y := congrArg Subtype.val (congrArg Prod.snd he)
      simpa only [fixbit, if_neg h] using congrFun (congrFun eq e) i
  have hc := Fintype.card_le_of_injective save hi
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Bit, ZMod.card] using hc

omit [Fintype I] in
private lemma cube_orth (test : I → E → Bit) (charge : I → Bit) (j : B)
    (x : Word E B) (hx : x ∈ pinned E j) (T : Finset I) (hT : (edge test T).Nonempty) :
    (∑ y, chars test (fun i _ => charge i) T x y) = 0 := by
  obtain ⟨e, he⟩ := hT
  let u : Word E B := fun a b => if a = e ∧ b = j then 1 else 0
  have hu : ∑ a ∈ edge test T, dotB (x a) (u a) = 1 := by
    have hxe : x e j = 1 := (mem_filter.mp hx).2 e
    simp [dotB, u, ite_and, mul_ite, ← ite_sum_zero, he, hxe]
  have add (a : E) (y : Word E B) :
      dotB (x a) ((y + u) a) = dotB (x a) (y a) + dotB (x a) (u a) := by
    simp [dotB, mul_add, sum_add_distrib]
  apply shift_zero _ u
  intro y
  rw [chars_expand, chars_expand]
  simp only [add, sum_add_distrib, hu, sign_mul, sign_one]
  ring

/-- The nonempty-boundary assumption is needed only inside the truncation. -/
theorem cube_score (test : I → E → Bit) (charge : I → Bit) (t : ℕ) (j : B)
    (h : ∀ T : Finset I, T.Nonempty → T.card ≤ t → (edge test T).Nonempty) :
    ((pinned E j).card : ℝ) *
      ((Fintype.card (Word E B) : ℝ) - (Groups021.ball I t).card) ≤
    score (walsh E B)
      (trunc (walsh E B) (chars test (fun i _ => charge i)) (Groups021.ball I t))
      (prodM (ind (pinned E j)) (ind univ)) :=
  guard test _ t _ _ (.inl rfl) (fun x hx T hT ht => cube_orth test charge j x hx T (h T hT ht))

end Cube
end
end Guard021
