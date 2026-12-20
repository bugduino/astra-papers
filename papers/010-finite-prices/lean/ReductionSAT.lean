import LexBoth
import Padding
namespace Astra.Finite.Cubic
noncomputable section
open Classical Finset CNF
set_option synthInstance.maxSize 8192
variable {n c : ℕ}

def amount (n c : ℕ) := 4096*M 0 + 2^96*(n + 1024*(c+1)^2)
lemma big (n c : ℕ) : 4096*M 0 ≤ amount n c := Nat.le_add_right _ _

lemma fits (n c : ℕ) : let m := M (index (amount n c))
    n ≤ 4*m ∧ need m c ≤ m := by
  have ht := (index_spec (big n c)).2
  have hh : n + 1024*(c+1)^2 < M (index (amount n c)) :=
    Nat.lt_of_mul_lt_mul_left ((Nat.le_add_left _ _).trans_lt (show 4096*M 0 + 2^96*(n + 1024*(c+1)^2) < _ from ht))
  exact ⟨by omega,CNF.enough (by omega)⟩

lemma distinct {U I P : Type} {L m : ℕ} (h : 5*L+1 ≤ m) :
    Function.Injective (lockExtra U I P h) := by
  rintro (a|a) (b|b) he <;> simp [lockExtra,pins,Fin.ext_iff] at * <;> omega

theorem reduction (F : CNF.Formula n c) :
    let N := amount n c
    let i := index N
    let fit := (index_spec (big n c)).1
    let h : 5*M i+1 ≤ N - (M i + 2048*M i + Fintype.card (P i)) :=
      by simpa only [T,Fintype.card_fin] using (full fit).2
    Function.Injective (lockExtra (U i) (I i) (P i) h) ∧
    ((pinned ((canonical i).family fit) (lockExtra (U i) (I i) (P i) h)
      (lock (CNF.encode F (fits n c).1 (fits n c).2))).Nonempty ↔ ∃ x, Satisfies F x) := by
  intro N i fit h
  exact ⟨distinct h,(canonical i).extension fit F _ _⟩
#print axioms reduction
end
end Astra.Finite.Cubic
