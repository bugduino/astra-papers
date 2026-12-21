import ChirpTime
namespace PriceTime
open Astra Astra.Finite Finset Classical
noncomputable section
set_option maxHeartbeats 240000
variable {α : Type} {Γ : Ctx α} {a b d n t k r : α → ℕ}
def negLine {p : ℕ} (h : p.Prime) (j : ℕ) :=
  (((root h : ZMod p) ^ j.choose 2)⁻¹).val
def posLine {p : ℕ} (h : p.Prime) (j : ℕ) :=
  ((root h : ZMod p) ^ j.choose 2).val
lemma evaluated (u : Fast Γ b) (v : Small Γ b) (hp : ∀ x, (b x).Prime)
    (j : Fast Γ a) (h : Small Γ a) :
    Fast Γ (fun x => negLine (hp x) (a x)) ∧ Fast Γ (fun x => posLine (hp x) (a x)) :=
  getRoot u v hp j h
lemma ready (u : Fast Γ b) (v : Small Γ b) (ht : ∀ x, 0 < b x)
    (j : Fast Γ a) (h : Small Γ a) :
    Fast Γ (fun x => negLine (prime_spec (ht x)).1 (a x)) ∧
    Fast Γ (fun x => posLine (prime_spec (ht x)).1 (a x)) :=
  evaluated (fieldPrime u v ht) (((Small.num 2).mul (v.pow 100)).mono
    fun x => (prime_spec (ht x)).2.2) (fun x => (prime_spec (ht x)).1) j h
lemma readLeft {k t r : ℕ} (hk : 0 < k) (ht : 0 < t) (hb : r ≤ t)
    (hkt : k ≤ t) (h17 : 17 ≤ t) (i : Fin (r*(2*k)+t)) :
    ((orderedLines hk ht hb hkt h17).c i).val = negLine (prime_spec ht).1 i.val := rfl
lemma readRight {k t r : ℕ} (hk : 0 < k) (ht : 0 < t) (hb : r ≤ t)
    (hkt : k ≤ t) (h17 : 17 ≤ t) (i : Fin (r*(2*k)+t)) :
    ((orderedLines hk ht hb hkt h17).d i).val = posLine (prime_spec ht).1 i.val := rfl
attribute [local irreducible] negLine posLine Astra.Finite.orderedLines
theorem lines (u : Fast Γ t) (v : Small Γ t)
    (hk : ∀ x, 0 < k x) (ht : ∀ x, 0 < t x) (hb : ∀ x, r x ≤ t x)
    (hkt : ∀ x, k x ≤ t x) (h17 : ∀ x, 17 ≤ t x)
    (i : ∀ x, Fin (r x*(2*k x)+t x)) (j : Fast Γ (fun x => (i x).val)) :

    Fast Γ (fun x => ((orderedLines (hk x) (ht x) (hb x) (hkt x) (h17 x)).c (i x)).val) ∧
      Fast Γ (fun x => ((orderedLines (hk x) (ht x) (hb x) (hkt x) (h17 x)).d (i x)).val) := by
  have hh : Small Γ (fun x => (i x).val) := by
    apply ((v.mul ((Small.num 2).mul v)).add v).mono
    intro x
    exact (i x).isLt.le.trans (Nat.add_le_add_right
      (Nat.mul_le_mul (hb x) (Nat.mul_le_mul_left 2 (hkt x))) _)
  have w := ready (b:=t) (a:=fun x => (i x).val) u v ht j hh
  exact And.intro
    (Fast.congr (a:=fun x => negLine (prime_spec (ht x)).1 (i x).val)
      (b:=fun x => ((orderedLines (hk x) (ht x) (hb x) (hkt x) (h17 x)).c (i x)).val)
      w.1 (fun x => (readLeft (hk x) (ht x) (hb x) (hkt x) (h17 x) (i x)).symm))
    (Fast.congr (a:=fun x => posLine (prime_spec (ht x)).1 (i x).val)
      (b:=fun x => ((orderedLines (hk x) (ht x) (hb x) (hkt x) (h17 x)).d (i x)).val)
      w.2 (fun x => (readRight (hk x) (ht x) (hb x) (hkt x) (h17 x) (i x)).symm))
#print axioms lines
end
end PriceTime
