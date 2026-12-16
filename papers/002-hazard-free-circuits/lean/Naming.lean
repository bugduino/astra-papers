import Greedy

/-!
Input positions are named by the bits of their indices. The successive
bits select different monomials from an explicit list of exponent vectors.
-/
namespace Hazard.Build.Naming
open Finset Recolor Fast
variable {n b r : ℕ} {K : Type}

def target (b r : ℕ) := decide (2^b ≤ (b+1)^r ∧ (b+1)^r ≤ 2^(2*b))

def radix (b : ℕ) := ((List.range (b+1)).find? (target b)).getD b

theorem radix_spec (hb : 1 ≤ b) :
    radix b ≤ b ∧ 2^b ≤ (b+1)^radix b ∧ (b+1)^radix b ≤ 2^(2*b) := by
  unfold radix
  cases h : (List.range (b+1)).find? (target b) with
  | none =>
    obtain ⟨r,hr,good⟩ := slots hb
    exact False.elim (List.find?_eq_none.mp h _ (List.mem_range.mpr (by omega : r < b+1))
      (decide_eq_true good))
  | some r =>
    exact ⟨Nat.le_of_lt_succ (List.mem_range.mp (List.mem_of_find?_eq_some h)),
      of_decide_eq_true (show target b r = true from List.find?_some h)⟩

def takeFirst (xs : List K) (nd : xs.Nodup) (sz : n ≤ xs.length) : Fin n ↪ K :=
  ⟨fun i => xs.get (Fin.castLE sz i),
    (List.nodup_iff_injective_get.mp nd).comp (Fin.castLE_injective sz)⟩

def vectors (b r : ℕ) := functions (List.finRange (b+1)) 0 (List.finRange r)

theorem vec_size (b r : ℕ) : (vectors b r).length = (b+1)^r := by
  simp only [vectors,functions_length,List.length_finRange]

theorem vec_nd (b r : ℕ) : (vectors b r).Nodup := by
  apply List.nodup_iff_injective_get.mpr
  apply ((Fintype.bijective_iff_surjective_and_card _).mpr ?_).1
  constructor
  · intro f
    exact List.mem_iff_get.mp
      (functions_full 0 (List.mem_finRange) (List.mem_finRange) f)
  · simp [vec_size,Fintype.card_fun]

def symbols (h : 2^b ≤ (b+1)^r) : Fin (2^b) ↪ (Fin r → Fin (b+1)) :=
  takeFirst (vectors b r) (vec_nd b r) (by rwa [vec_size])

def digits (n d : ℕ) (i : Fin n) : Finset (Fin d) :=
  univ.filter (fun j => i.val.testBit j.val = true)

theorem different {d : ℕ} (h : n ≤ 2^d) : Function.Injective (digits n d) := by
  intro i j e
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < d
  · have eq : (⟨t,ht⟩ : Fin d) ∈ digits n d i ↔ (⟨t,ht⟩ : Fin d) ∈ digits n d j := by rw [e]
    simpa [digits] using eq
  · have size := h.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt ht))
    rw [Nat.testBit_lt_two_pow (i.isLt.trans_le size), Nat.testBit_lt_two_pow (j.isLt.trans_le size)]

def node (b : ℕ) : Slot b → Fin (2*(b+1))
  | none => ⟨0,by omega⟩
  | some (false,i) => ⟨i.val + 1,by omega⟩
  | some (true,i) => ⟨i.val + b + 1,by omega⟩

theorem node_inj (b : ℕ) : Function.Injective (node b) := by
  rintro (_|⟨_|_,i⟩) (_|⟨_|_,j⟩) <;> simp [node,Fin.ext_iff] <;> omega

def points (xs : List K) (nd : xs.Nodup) (room : 2*(b+1) ≤ xs.length) : Slot b ↪ K :=
  (⟨node b,node_inj b⟩ : Slot b ↪ _).trans (takeFirst xs nd room)

def assign (h : 2^b ≤ (b+1)^r) (i : Fin n) : Name (Fin r) :=
  (digits n (2^b) i).image fun t => word r (symbols h t)

theorem assign_eq (h : 2^b ≤ (b+1)^r) (i : Fin n) :
    assign h i = encode (fun t => word r (symbols h t)) (digits n (2^b) i) := by
  unfold assign encode
  congr 1
  exact Subsingleton.elim _ _

#guard radix 4 == 2
#guard (assign (b:=3) (r:=2) (by decide) (⟨7,by decide⟩ : Fin 8)).card == 3
#print axioms different
#print axioms assign

end Hazard.Build.Naming
