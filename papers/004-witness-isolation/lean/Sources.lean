import Combine
import Observer

namespace Iso
noncomputable section

variable {P I J : Type} {m l n : ℕ}

def Yes (h : V P × V J → Bool) (x : V P) := ∃! z, solution h x z
def No (h : V P × V J → Bool) (x : V P) := ∀ z, ¬ solution h x z

abbrev Challenges (h : V P × V J → Bool) :=
  {u : V P × V P // Yes h u.1 ∧ No h u.2}

variable (h : V P × V J → Bool)

def pos (a : Challenges h) := a.val.1
def neg (a : Challenges h) := a.val.2
def mark (a : Challenges h) := Classical.choose a.property.1

theorem marked (a : Challenges h) (z : V J) :
    solution h (pos h a) z ↔ z = mark h a := by
  have hh := Classical.choose_spec a.property.1
  exact ⟨hh.2 z,fun hz => hz.symm ▸ hh.1⟩

abbrev Tests (P : Type) (n : ℕ) := {f : V P → Bool // Sig (ports id) n f}

def loss (n : ℕ) (f : Tests P n) (a : Challenges h) :=
  bit (f.val (pos h a) = true) - bit (f.val (neg h a) = true)

theorem loss_bound (n : ℕ) (f : Tests P n) (a : Challenges h) :
    |loss h n f a| ≤ 1 := by
  unfold loss
  cases h₁ : f.val (pos h a) <;> cases h₂ : f.val (neg h a) <;> norm_num

theorem final_list (R : Fin m → Fin l → Row I)
    (x : Fin m → Challenges h) (i : Fin m) :
    solution (merged h R) (group (line (pos h) (neg h) x i m)) =
      restricted (R i) (mark h (x i)) := by
  apply single_source
  · intro z; simpa [line] using marked h (x i) z
  · intro j hj z
    simpa [line,hj,not_le.mpr j.isLt,neg] using (x j).property.2 z

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def scoreAt (l : ℕ) (M : Ret (I ⊕ J)) (x : Challenges h) (a : Fin l → Row I) :=
  bit ((slice (fiber M (mark h x)) a).card = 1)

/-- The circuit per tag list is allowed to be different. The random tape
couples its seed choices to one independent finite experiment. -/
structure Machine (m l b : ℕ) (C : ℝ) (P I J : Type) [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (h : V P × V J → Bool)
    (R : Fin m → Fin l → Row I) where
  s : ℕ
  r : ℕ
  rows : V (Fin m × P) × V (Fin s) → Fin r → Row (I ⊕ J)
  seed : s ≤ b
  range : r ≤ b
  small : Net (reads (Fin m × P) (Fin s)) b (outputBank rows)
  guarantee : ∀ u, (∃ z, solution (merged h R) u z) → Flat (solution (merged h R) u) →
    C / Fintype.card (I ⊕ J) ≤
      (D.avg (V (Fin s))).E (fun w => bit
        (∃! z, solution (merged h R) u z ∧ accepts (rows (u,w)) z))

variable {b : ℕ} {C : ℝ}
abbrev Machines (h : V P × V J → Bool) (I : Type) [Fintype I] [DecidableEq I]
    (m l b : ℕ) (C : ℝ) :=
  (R : Fin m → Fin l → Row I) → Machine m l b C P I J h R

def operate (M : Machines h I m l b C) (u : Fin m → V P)
    (R : Fin m → Fin l → Row I) (s : Tape) :=
  Ret.solve ((M R).rows (group u,s (M R).s))

def promised (J : Type) [Fintype J] (C : ℝ) (a : Fin l → Row I) :=
  C / Fintype.card (I ⊕ J) * bit (slice Finset.univ a).Nonempty

theorem final_pay (M : Machines h I m l b C)
    (x : Fin m → Challenges h) (R : Fin m → Fin l → Row I) (i : Fin m) :
    promised J C (R i) ≤ (tapes (b+1)).E
      (trial (pos h) (neg h) (operate h M) (scoreAt h l) i m x R) := by
  unfold promised
  by_cases hn : (slice Finset.univ (R i)).Nonempty
  · rw [bit_one hn, mul_one]
    let u := group (line (pos h) (neg h) x i m)
    have he : solution (merged h R) u = restricted (R i) (mark h (x i)) :=
      final_list h R x i
    have hex : ∃ z, solution (merged h R) u z := by
      obtain ⟨v,hv⟩ := hn
      rw [he]
      exact ⟨pack v (mark h (x i)),(Finset.mem_filter.mp hv).2,rfl⟩
    have hf : Flat (solution (merged h R) u) := he.symm ▸ restricted_flat _ _
    have hg := (M R).guarantee u hex hf
    rw [← tape_law (b+1) _ (Nat.lt_succ_of_le (M R).seed)] at hg
    apply hg.trans_eq
    apply D.congr
    intro w
    simp only [trial,operate,scoreAt,score_iff,he,u,and_comm]
  · rw [bit_zero hn, mul_zero]
    exact D.ge _ fun _ => (bit_bounds _).1

end
end Iso
