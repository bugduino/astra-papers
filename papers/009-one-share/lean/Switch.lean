import Flagged

/-! A two-clause switch. Even a negative instance leaves an accepting
assignment after encoding, without inspecting its satisfiability. -/
namespace Astra.Share
noncomputable section
open Classical Finset CNF
variable {n c : ℕ}

def slots (n c : ℕ) := n+c+1
def bit (n c : ℕ) : Fin (slots n c) := ⟨0,by unfold slots; omega⟩
def varIx (c : ℕ) (i : Fin n) : Fin (slots n c) := ⟨1+i.val,by unfold slots; omega⟩
def auxIx (n : ℕ) (i : Fin c) : Fin (slots n c) := ⟨1+n+i.val,by unfold slots; omega⟩
def wire (c : ℕ) (a : Lit n) : Lit (slots n c) := (a.1,varIx c a.2)

def triple {m} (a b d : Lit m) (j : Fin 3) : Lit m :=
  if j = 0 then a else if j = 1 then b else d

def guard (F : Formula n c) : Formula (slots n c) (c+c) :=
  Fin.addCases
    (fun i => triple (true,bit n c) (wire c (F i 0)) (false,auxIx n i))
    (fun i => triple (true,auxIx n i) (wire c (F i 1)) (wire c (F i 2)))

lemma three {α : Type} (f : Fin 3 → α) (p : α → Prop) :
    (∃ i : Fin 3, p (f i)) ↔ p (f 0) ∨ p (f 1) ∨ p (f 2) := by
  constructor
  · rintro ⟨i,hi⟩
    have hu : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hu with rfl|rfl|rfl <;> tauto
  · rintro (h|h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩

lemma clause (F : Formula n c) (x : Bits (slots n c)) :
    Satisfies (guard F) x ↔ ∀ i,
      (x (bit n c) ≠ true ∨ x (varIx c (F i 0).2) ≠ (F i 0).1 ∨ x (auxIx n i) ≠ false) ∧
      (x (auxIx n i) ≠ true ∨ x (varIx c (F i 1).2) ≠ (F i 1).1 ∨ x (varIx c (F i 2).2) ≠ (F i 2).1) := by
  let ok (a : Lit (slots n c)) := x a.2 ≠ a.1
  have h0 (i : Fin c) : (∃ j, ok (guard F (Fin.castAdd c i) j)) ↔
      (x (bit n c) ≠ true ∨ x (varIx c (F i 0).2) ≠ (F i 0).1 ∨ x (auxIx n i) ≠ false) := by
    rw [three _ ok]
    simp [guard,ok,triple,wire]
  have h1 (i : Fin c) : (∃ j, ok (guard F (Fin.natAdd c i) j)) ↔
      (x (auxIx n i) ≠ true ∨ x (varIx c (F i 1).2) ≠ (F i 1).1 ∨ x (varIx c (F i 2).2) ≠ (F i 2).1) := by
    rw [three _ ok]
    unfold guard
    rw [Fin.addCases_right]
    simp [ok,triple,wire]
  constructor
  · exact fun h i => ⟨(h0 i).mp (h _),(h1 i).mp (h _)⟩
  intro h i
  exact Fin.addCases (motive:=fun j => ∃ k, ok (guard F j k))
    (fun j => (h0 j).mpr (h j).1) (fun j => (h1 j).mpr (h j).2) i

theorem always (F : Formula n c) : Satisfies (guard F) (fun _ => false) := by
  rw [clause]
  simp

/-- All assignments projecting to a true switch are genuine witnesses,
and every witness extends. -/
theorem switch_iff (F : Formula n c) (w : Bits n) :
    Satisfies F w ↔ ∃ x, Satisfies (guard F) x ∧ x (bit n c) = true ∧ x ∘ varIx c = w := by
  constructor
  · intro h
    let x : Bits (slots n c) := fun j =>
      if j.val = 0 then true else if hi : j.val-1 < n then w ⟨j.val-1,hi⟩
      else if hj : j.val-1-n < c then
        let a := F ⟨j.val-1-n,hj⟩ 0
        decide (w a.2 = a.1)
      else false
    have hx (i : Fin n) : x (varIx c i) = w i := by
      simp [x,varIx,Nat.add_sub_cancel_left,show 1+i.val ≠ 0 by omega,i.isLt]
    have hy (i : Fin c) : x (auxIx n i) = decide (w (F i 0).2 = (F i 0).1) := by
      simp [x,auxIx,show 1+n+i.val ≠ 0 by omega,show 1+n+i.val-1 = n+i.val by omega,
        show ¬ n+i.val < n by omega,i.isLt]
    refine ⟨x,?_,rfl,funext hx⟩
    rw [clause]
    intro i
    have hi := (three (F i) (fun a => w a.2 ≠ a.1)).mp (h i)
    simp only [hx,hy]
    by_cases ha : w (F i 0).2 = (F i 0).1
    · exact ⟨Or.inr (Or.inr (by simp [ha])),Or.inr (hi.resolve_left (not_not.mpr ha))⟩
    exact ⟨Or.inr (Or.inl ha),Or.inl (by simp [ha])⟩
  · rintro ⟨x,hx,ht,rfl⟩ i
    obtain ⟨hu,hv⟩ := (clause F x).mp hx i
    apply (three (F i) (fun a => (x ∘ varIx c) a.2 ≠ a.1)).mpr
    rcases hu with hf | ha | hp
    · exact (hf ht).elim
    · exact Or.inl ha
    · exact Or.inr (hv.resolve_left (not_not.mpr (by cases hh : x (auxIx n i) <;> simp_all)))

end
end Astra.Share
