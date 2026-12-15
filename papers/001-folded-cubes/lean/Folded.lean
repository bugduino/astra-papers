import Storage

/-!
The quotient by antipodal pairs, the coordinate change in §2.1, and
the two bounds of Theorem 1 on storage sets and actual broadcast images.
-/

namespace CubeBound
noncomputable section
open scoped Classical

/-- Flip a retained bit, or flip the deleted bit and renormalize. -/
def FoldAdj (k : ℕ) (u v : Word Unit k) : Prop :=
  2*k - same k u v = 1 ∨ same k u v = 0

namespace Fold
abbrev V (k : ℕ) := Word Unit k

def flip : (k : ℕ) → V k → V k
  | 0, x => x
  | k+1, x => ((!x.1.1, !x.1.2), flip k x.2)

def wt : (k : ℕ) → V k → ℕ
  | 0, _ => 0
  | k+1, x => x.1.1.toNat + x.1.2.toNat + wt k x.2

@[simp] theorem flip_flip (k : ℕ) (x : V k) : flip k (flip k x) = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change PairBit × V k at x
    simp [flip, ih]

theorem flip_wt (k : ℕ) (x : V k) : wt k (flip k x) + wt k x = 2*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change PairBit × V k at x
    rcases x with ⟨⟨a,b⟩,x⟩
    specialize ih x
    cases a <;> cases b <;> simp only [wt, flip, Bool.not_true, Bool.not_false,
      Bool.toNat_true, Bool.toNat_false] <;> omega

theorem flip_same (k : ℕ) (x y : V k) :
    same k (flip k x) y + same k x y = 2*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change PairBit × V k at x y
    rcases x with ⟨⟨a,b⟩,x⟩
    rcases y with ⟨⟨c,d⟩,y⟩
    specialize ih x y
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp only [same, flip, agrees, Bool.not_true, Bool.not_false, Bool.true_eq_false,
        Bool.false_eq_true, if_true, if_false] <;> omega

theorem parity (k : ℕ) (x y : V k) :
    (same k x y + wt k x + wt k y) % 2 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change PairBit × V k at x y
    rcases x with ⟨⟨a,b⟩,x⟩
    rcases y with ⟨⟨c,d⟩,y⟩
    specialize ih x y
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp only [same, wt, agrees, Bool.toNat_true, Bool.toNat_false,
        Bool.true_eq_false, Bool.false_eq_true, if_true, if_false] <;> omega

theorem same_sym (k : ℕ) (x y : V k) : same k x y = same k y x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [same, same, ih x.2 y.2]
    simp [agrees, eq_comm]

theorem flip_same_right (k : ℕ) (x y : V k) :
    same k x (flip k y) + same k x y = 2*k := by
  rw [same_sym k x, same_sym k x y]
  exact flip_same _ _ _

/-- Identify each antipodal class by its unique last-bit-zero representative. -/
def rep (k : ℕ) (x : V k × Bool) := if x.2 then flip k x.1 else x.1

theorem rep_eq (k : ℕ) (x y : V k × Bool) :
    rep k x = rep k y ↔ x = y ∨ x = (flip k y.1, !y.2) := by
  rcases x with ⟨x,a⟩
  rcases y with ⟨y,b⟩
  have inv : flip k x = y ↔ x = flip k y :=
    ⟨fun h => by rw [← h, flip_flip], fun h => by rw [h, flip_flip]⟩
  cases a <;> cases b <;> simp [rep, inv]
  exact ⟨fun h => by simpa using congrArg (flip k) h, fun h => congrArg (flip k) h⟩

/-- Hamming distance one in all 2k+1 coordinates, before identification. -/
def oneStep (k : ℕ) (x y : V k × Bool) : Prop :=
  (2*k - same k x.1 y.1) + (if x.2 = y.2 then 0 else 1) = 1

theorem quotient_adjacency (k : ℕ) (x y : V k) :
    FoldAdj k x y ↔ ∃ u v, rep k u = x ∧ rep k v = y ∧ oneStep k u v := by
  constructor
  · rintro (h|h)
    · exact ⟨(x,false),(y,false),rfl,rfl,by simpa [oneStep] using h⟩
    · refine ⟨(x,false),(flip k y,true),rfl,flip_flip k y,?_⟩
      have f := flip_same_right k x y
      simp only [oneStep, Bool.false_eq_true, if_false]
      omega
  · rintro ⟨⟨u,a⟩,⟨v,b⟩,rfl,rfl,h⟩
    have hu := flip_same k u v
    have hv := flip_same_right k u v
    have huv := flip_same k u (flip k v)
    cases a <;> cases b <;> simp [rep, oneStep, FoldAdj] at h ⊢ <;> omega

def T (k : ℕ) (x : V k) : V k := if wt k x % 2 = 0 then x else flip k x

@[simp] theorem T_invol (k : ℕ) (x : V k) : T k (T k x) = x := by
  have h := flip_wt k x
  unfold T
  split
  · rfl
  · rw [if_neg (by omega), flip_flip]

theorem change_coordinates (k : ℕ) (x y : V k) :
    FoldAdj k x y ↔ same k (T k x) (T k y) ≤ 1 := by
  have hx := flip_same k x y
  have hy := flip_same_right k x y
  have hxy := flip_same k x (flip k y)
  have he := parity k x y
  unfold T FoldAdj
  split_ifs <;> omega

#print axioms quotient_adjacency
#print axioms change_coordinates
#print axioms T_invol
#print axioms rep_eq

end Fold
end
end CubeBound
