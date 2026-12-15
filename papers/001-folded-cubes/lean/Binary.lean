import Bounds
import Mathlib.Data.ZMod.Defs

/-!
The binary construction in §4, in the coordinates before the change of
labels. The four slices of a word are the four ordinary coefficients
for the new pair of bits. `expand` changes from the paper's basis to
these ordinary coefficients. Both the kernel and the image are counted
by bijections. All calculations work over any abelian group of binary
blocks, including the one-bit alphabet.
-/

namespace CubeBound
noncomputable section
open scoped Classical
namespace Binary
open Fold

abbrev Vec (k : ℕ) (B : Type) := V k → B

variable {k : ℕ}

theorem same_flip (k) (u v : V k) : same k (flip k u) (flip k v) = same k u v := by
  have := flip_same k u (flip k v)
  have := flip_same_right k u v
  omega

theorem same_le (k) (u v : V k) : same k u v ≤ 2*k := by
  have := flip_same k u v
  omega

theorem same_full (k) (u v : V k) : same k u v = 2*k ↔ v = u := by
  induction k with
  | zero => exact iff_of_true rfl (Subsingleton.elim (α := Unit) _ _)
  | succ k ih =>
    obtain ⟨⟨a,b⟩,u⟩ := u
    obtain ⟨⟨c,d⟩,v⟩ := v
    specialize ih u v
    have := same_le k u v
    change _ ↔ ((c,d),v) = ((a,b),u)
    simp only [same, agrees, Prod.mk.injEq, eq_comm (a := c), eq_comm (a := d)]
    rw [← ih]
    clear ih
    split_ifs <;> simp_all <;> omega

theorem same_zero (k) (u v : V k) : same k u v = 0 ↔ v = flip k u := by
  rw [← same_full]
  have := flip_same k u v
  omega

variable {B : Type} [AddCommGroup B]

/-- Pullback along the all-ones translation. -/
def P (x : Vec k B) : Vec k B := fun i => x (flip k i)

/-- Sum over the ordinary single-bit flips, without the antipodal edge. -/
def H (x : Vec k B) : Vec k B := fun i =>
  ∑ j : V k, if 2*k - same k i j = 1 then x j else 0

/-- The parity operator I + A. At k = 0 the two coincident terms cancel. -/
def D (x : Vec k B) : Vec k B := x + H x + P x

@[simp] theorem P_add (x y : Vec k B) : P (x+y) = P x + P y := rfl
@[simp] theorem P_zero : P (0 : Vec k B) = 0 := rfl
omit [AddCommGroup B] in
@[simp] theorem P_twice (x : Vec k B) : P (P x) = x := by
  funext i
  simp [P]

@[simp] theorem D_add (x y : Vec k B) : D (x+y) = D x + D y := by
  have hh : H (x+y) = H x + H y := by
    funext i
    simp only [H, Pi.add_apply, ← Finset.sum_add_distrib, ite_add_ite, add_zero]
  simp [D, hh, add_assoc, add_comm, add_left_comm]

@[simp] theorem D_zero : D (0 : Vec k B) = 0 := by
  funext i
  simp [D, H]

@[simp] theorem D_P (x : Vec k B) : D (P x) = P (D x) := by
  have hh : H (P x) = P (H x) := by
    funext i
    apply Fintype.sum_equiv (⟨flip k, flip k, flip_flip k, flip_flip k⟩ : V k ≃ V k)
    intro j
    simp [P, same_flip]
  simp [D, hh]

/-- For positive k this is exactly the graph parity map. -/
theorem D_apply (hk : k ≥ 1) (x : Vec k B) (i : V k) :
    D x i = x i + ∑ j : V k, if FoldAdj k i j then x j else 0 := by
  have E (j : V k) : (if FoldAdj k i j then x j else 0) =
      (if 2*k - same k i j = 1 then x j else 0) +
      (if j = flip k i then x j else 0) := by
    unfold FoldAdj
    rw [← same_zero]
    split_ifs <;> first | omega | simp only [add_zero, zero_add]
  simp only [D, H, P, Pi.add_apply, E, Finset.sum_add_distrib, Fintype.sum_ite_eq', add_assoc]

/-- Every receiver can decode by removing the known neighboring bits. -/
theorem decode (hk : k ≥ 1) (i : V k) (x y : Vec k B) (hd : D x = D y)
    (agree : ∀ j, FoldAdj k i j → x j = y j) : x i = y i := by
  have h := congrFun hd i
  rw [D_apply hk, D_apply hk] at h
  have he (j : V k) : (if FoldAdj k i j then x j else 0) =
      (if FoldAdj k i j then y j else 0) := by
    split_ifs with hj
    · exact agree j hj
    · rfl
  simp only [he, add_left_inj] at h
  exact h

def cut (x : Vec (k+1) B) (p : PairBit) : Vec k B := fun i => x (p,i)

private theorem H_slice (x : Vec (k+1) B) (p q : PairBit) (i : V k) :
    (∑ j : V k, if 2*(k+1) - (agrees p q + same k i j) = 1 then cut x q j else 0) =
      if agrees p q = 2 then H (cut x q) i else
        if agrees p q = 1 then cut x q i else 0 := by
  by_cases e : agrees p q = 2
  · rw [if_pos e, H]
    refine Fintype.sum_congr _ _ fun j => ?_
    have a : 2*(k+1) - (agrees p q + same k i j) = 2*k - same k i j := by omega
    rw [a]
  rw [if_neg e]
  by_cases f : agrees p q = 1
  · rw [if_pos f]
    have a (j : V k) : 2*(k+1) - (agrees p q + same k i j) = 1 ↔ j = i := by
      rw [← same_full]
      omega
    simp only [a, Fintype.sum_ite_eq']
  rw [if_neg f]
  have z : agrees p q = 0 := by
    unfold agrees at *
    split_ifs at * <;> omega
  apply Fintype.sum_eq_zero
  intro j
  have := same_le k i j
  exact if_neg (by omega)

theorem H_cut (x : Vec (k+1) B) (a b : Bool) :
    cut (H x) (a,b) = H (cut x (a,b)) + cut x (!a,b) + cut x (a,!b) := by
  funext i
  change (∑ j : PairBit × V k, if 2*(k+1) - (agrees (a,b) j.1 + same k i j.2) = 1
    then cut x j.1 j.2 else 0) = _
  rw [Fintype.sum_prod_type]
  simp only [H_slice, PairBit, Fintype.sum_prod_type, Fintype.sum_bool, Pi.add_apply]
  cases a <;> cases b <;> simp [agrees, add_comm, add_assoc, add_left_comm]

variable (two : ∀ x : B, x+x = 0)
include two in
theorem double (x : Vec k B) : x+x = 0 := funext fun i => two (x i)
include two in
theorem cancel₂ (x y : Vec k B) : x+(x+y) = y := by
  rw [←add_assoc, double two, zero_add]

include two in
theorem D_cut (x : Vec (k+1) B) (a b : Bool) :
    cut (D x) (a,b) = D (cut x (a,b)) + P (cut x (a,b)) +
      cut x (!a,b) + cut x (a,!b) + P (cut x (!a,!b)) := by
  have E : cut (D x) (a,b) = cut x (a,b) + cut (H x) (a,b) + P (cut x (!a,!b)) := rfl
  rw [E, H_cut, D]
  simp only [add_assoc, cancel₂ two]

abbrev Quad (k : ℕ) (B : Type) := Vec k B × Vec k B × Vec k B × Vec k B

def parts (k) (B : Type) : Vec (k+1) B ≃ Quad k B where
  toFun x := (cut x (false,false), cut x (false,true), cut x (true,false), cut x (true,true))
  invFun y := fun i =>
    if i.1.1 then (if i.1.2 then y.2.2.2 else y.2.2.1) i.2
    else (if i.1.2 then y.2.1 else y.1) i.2
  left_inv x := by
    funext i
    obtain ⟨⟨a,b⟩,i⟩ := i
    cases a <;> cases b <;> rfl
  right_inv y := rfl

/-- Convert coefficients in the basis (1, X, Y, XY), with X,Y the two
new single-bit shifts plus P, to coefficients in the ordinary basis. -/
def basis : Quad k B → Quad k B
  | (a,b,c,d) => (a + P b + P c + d, b + P d, c + P d, d)

include two in
theorem basis_invol : Function.Involutive (basis (k := k) (B := B)) := by
  rintro ⟨a,b,c,d⟩
  simp [basis, add_assoc, add_comm, add_left_comm, double two, cancel₂ two]

def expand (k) : Quad k B ≃ Vec (k+1) B :=
  (show Quad k B ≃ Quad k B from
    ⟨basis, basis, basis_invol two, basis_invol two⟩).trans (parts k B).symm

def step : Quad k B → Quad k B
  | (a,b,c,d) => (D a, D b, D c, D d + P a)

def rows : Quad k B → Quad k B
  | (a,b,c,d) => (D a + P a + c + b + P d,
      D b + P b + d + a + P c, D c + P c + a + d + P b, D d + P d + b + c + P a)

include two in
theorem rows_eq (x : Vec (k+1) B) :
    parts k B (D x) = rows (parts k B x) := by
  exact Prod.ext (D_cut two x false false) (Prod.ext (D_cut two x false true)
    (Prod.ext (D_cut two x true false) (D_cut two x true true)))

include two in
theorem rows_basis (t : Quad k B) :
    rows (basis t) = basis (step t) := by
  obtain ⟨a,b,c,d⟩ := t
  simp [rows, basis, step, add_assoc, add_comm, add_left_comm, double two, cancel₂ two]

@[simp] theorem parts_expand (t : Quad k B) :
    parts k B (expand two k t) = basis t := (parts k B).apply_symm_apply _

theorem triangle (t : Quad k B) :
    D (expand two k t) = expand two k (step t) := by
  apply (parts k B).injective
  rw [rows_eq two, parts_expand, rows_basis two, parts_expand]

include two in
theorem D_base (x : Vec 0 B) : D x = 0 := by
  funext i
  simp [D, H, P, Fold.flip, two]

@[simp] theorem expand_zero (k : ℕ) :
    expand two k (0,0,0,0) = 0 := by
  apply (parts k B).injective
  rw [parts_expand]
  simp [basis]
  rfl

include two in
theorem square_zero (k : ℕ) (x : Vec k B) : D (D x) = 0 := by
  induction k with
  | zero => exact D_base two _
  | succ k ih =>
    obtain ⟨⟨a,b,c,d⟩,rfl⟩ := (expand two k).surjective x
    rw [triangle, triangle]
    simp [step, ih, double two]
    exact expand_zero two k

/-- Every solution of the parity equations is a storage codeword. -/
abbrev Kernel (k : ℕ) (B : Type) [AddCommGroup B] := { x : Vec k B // D x = 0 }

theorem kernel_iff (a b c d : Vec k B) :
    D (expand two k (a,b,c,d)) = 0 ↔
      a = P (D d) ∧ D b = 0 ∧ D c = 0 := by
  rw [triangle, ← expand_zero two k, (expand two k).injective.eq_iff]
  simp only [step, Prod.mk.injEq]
  constructor
  · rintro ⟨_,hb,hc,h⟩
    refine ⟨?_,hb,hc⟩
    have e : P a = D d := add_left_cancel (h.trans (double two _).symm)
    rw [← e, P_twice]
  · rintro ⟨rfl,hb,hc⟩
    simp [square_zero two, hb, hc, double two]

/-- Encoder outputs are the attainable lists of row parities. -/
abbrev Image (k : ℕ) (B : Type) [AddCommGroup B] :=
  Set.range (D (k := k) (B := B))

theorem image_iff (a b c d : Vec k B) :
    expand two k (a,b,c,d) ∈ Image (k+1) B ↔
      a = P (D d) ∧ b ∈ Image k B ∧ c ∈ Image k B := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨⟨a',b',c',d'⟩,rfl⟩ := (expand two k).surjective x
    rw [triangle, (expand two k).injective.eq_iff] at hx
    simp only [step, Prod.mk.injEq] at hx
    obtain ⟨rfl,rfl,rfl,rfl⟩ := hx
    refine ⟨?_,⟨b',rfl⟩,⟨c',rfl⟩⟩
    simp [square_zero two]
  · rintro ⟨rfl,⟨b',rfl⟩,⟨c',rfl⟩⟩
    refine ⟨expand two k (P d,b',c',0), ?_⟩
    rw [triangle]
    simp [step]

/-- For either kernel or image, choose d freely and take b,c from the
corresponding space one step earlier. The coefficient a is forced. -/
def param (S : Vec k B → Prop) (T : Vec (k+1) B → Prop)
    (test : ∀ a b c d, T (expand two k (a,b,c,d)) ↔ a = P (D d) ∧ S b ∧ S c) :
    (Vec k B × Subtype S × Subtype S) ≃ Subtype T :=
  Equiv.ofBijective
    (fun t => ⟨expand two k (P (D t.1),t.2.1.val,t.2.2.val,t.1),
      (test _ _ _ _).mpr ⟨rfl,t.2.1.property,t.2.2.property⟩⟩)
    (by
      constructor
      · rintro ⟨d,b,c⟩ ⟨d',b',c'⟩ he
        have h := (expand two k).injective (congrArg Subtype.val he)
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2.2.2 (Prod.ext (Subtype.ext h.2.1) (Subtype.ext h.2.2.1))
      · rintro ⟨x,hx⟩
        obtain ⟨⟨a,b,c,d⟩,rfl⟩ := (expand two k).surjective x
        obtain ⟨rfl,hb,hc⟩ := (test a b c d).mp hx
        exact ⟨(d,⟨b,hb⟩,⟨c,hc⟩),rfl⟩)

def kernelStep (k) : (Vec k B × Kernel k B × Kernel k B) ≃ Kernel (k+1) B :=
  param two (fun x => D x = 0) (fun x => D x = 0) (kernel_iff two)

def imageStep (k) : (Vec k B × Image k B × Image k B) ≃ Image (k+1) B :=
  param two (fun x => x ∈ Image k B) (fun x => x ∈ Image (k+1) B) (image_iff two)

def stored (k : ℕ) := (4^k + 2^k) / 2
def sent (k : ℕ) := (4^k - 2^k) / 2

theorem stored_succ (k : ℕ) : stored (k+1) = 4^k + (stored k + stored k) := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [stored, pow_succ]
    omega

theorem sent_succ (k : ℕ) : sent (k+1) = 4^k + (sent k + sent k) := by
  cases k with
  | zero => rfl
  | succ k =>
    have : 2^k ≤ 4^k := Nat.pow_le_pow_left (by decide) k
    simp only [sent, pow_succ]
    omega

section Counts
variable [Fintype B]

include two in
theorem card_kernel (k : ℕ) : Fintype.card (Kernel k B) = Fintype.card B ^ stored k := by
  induction k with
  | zero =>
    let e : Vec 0 B ≃ Kernel 0 B :=
      ⟨fun x => ⟨x,D_base two x⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩
    rw [← Fintype.card_congr e, Fintype.card_fun, word_count]
    rfl
  | succ k ih =>
    rw [← Fintype.card_congr (kernelStep two k), Fintype.card_prod, Fintype.card_prod,
      ih, Fintype.card_fun, word_count, Fintype.card_unit, mul_one, stored_succ, pow_add, pow_add]

include two in
theorem card_image (k : ℕ) : Fintype.card (Image k B) = Fintype.card B ^ sent k := by
  induction k with
  | zero =>
    let e : Unit ≃ Image 0 B :=
      ⟨fun _ => ⟨0,⟨0,D_zero⟩⟩, fun _ => (), fun _ => rfl, by
        rintro ⟨_,x,rfl⟩
        exact Subtype.ext (D_base two x).symm⟩
    rw [← Fintype.card_congr e, Fintype.card_unit]
    exact (pow_zero _).symm
  | succ k ih =>
    rw [← Fintype.card_congr (imageStep two k), Fintype.card_prod, Fintype.card_prod,
      ih, Fintype.card_fun, word_count, Fintype.card_unit, mul_one, sent_succ, pow_add, pow_add]
end Counts

/-! Explicit basis rows. Keep all rows in slice 11 and recursively
selected rows in 01 and 10. The full vector of row parities is recovered
from these, and every assignment to the selected rows occurs. -/
def Rows : ℕ → Type
  | 0 => Empty
  | k+1 => V k ⊕ (Rows k ⊕ Rows k)

def rowsFinite : (k : ℕ) → Fintype (Rows k)
  | 0 => inferInstanceAs (Fintype Empty)
  | k+1 => by
    letI := rowsFinite k
    exact inferInstanceAs (Fintype (V k ⊕ (Rows k ⊕ Rows k)))
attribute [instance] rowsFinite

theorem card_rows (k : ℕ) : Fintype.card (Rows k) = sent k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Fintype.card (V k ⊕ (Rows k ⊕ Rows k)) = _
    rw [Fintype.card_sum, Fintype.card_sum, ih, sent_succ, word_count,
      Fintype.card_unit, mul_one]

def row : ∀ k, Rows k → V k
  | 0, i => Empty.elim i
  | _+1, .inl i => ((true,true),i)
  | k+1, .inr (.inl i) => ((false,true),row k i)
  | k+1, .inr (.inr i) => ((true,false),row k i)

def readRows (y : Image k B) (i : Rows k) : B := y.val (row k i)

include two in
theorem separates (k : ℕ) : Function.Injective (readRows (k := k) (B := B)) := by
  induction k with
  | zero =>
    rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩ _
    exact Subtype.ext ((D_base two x).trans (D_base two y).symm)
  | succ k ih =>
    intro x y he
    obtain ⟨⟨d,b,c⟩,rfl⟩ := (imageStep two k).surjective x
    obtain ⟨⟨d',b',c'⟩,rfl⟩ := (imageStep two k).surjective y
    have ed : d = d' := funext fun i => congrFun he (.inl i)
    subst d'
    have eb : b = b' := by
      apply ih
      funext i
      have e : b.val (row k i) + P d (row k i) = b'.val (row k i) + P d (row k i) :=
        congrFun he (.inr (.inl i))
      exact add_right_cancel e
    have ec : c = c' := by
      apply ih
      funext i
      have e : c.val (row k i) + P d (row k i) = c'.val (row k i) + P d (row k i) :=
        congrFun he (.inr (.inr i))
      exact add_right_cancel e
    rw [eb,ec]

variable [Fintype B]
include two in
theorem basis_rows (k : ℕ) : Function.Bijective (readRows (k := k) (B := B)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨separates two k, by rw [card_image two, Fintype.card_fun, card_rows]⟩

/-- Send one symbol per selected row, with no unused strings. -/
def send (x : Vec k B) : Rows k → B := fun i => D x (row k i)

omit [Fintype B] in
theorem send_add (x y : Vec k B) : send (x+y) = send x + send y := by
  funext i
  simp [send]

omit [Fintype B] in
theorem send_apply (hk : k ≥ 1) (x : Vec k B) (i : Rows k) :
    send x i = x (row k i) +
      ∑ j : V k, if FoldAdj k (row k i) j then x j else 0 := D_apply hk x _

include two in
theorem onto (k : ℕ) : Function.Surjective (send (k := k) (B := B)) := by
  intro z
  obtain ⟨⟨_,x,rfl⟩,he⟩ := (basis_rows two k).surjective z
  exact ⟨x,he⟩

omit [Fintype B] in
include two in
theorem broadcast (hk : k ≥ 1) : Broadcast k (send (k := k) (B := B)) := by
  intro i x y h
  have he : (⟨D x,x,rfl⟩ : Image k B) = ⟨D y,y,rfl⟩ := separates two k h
  exact decode hk i x y (congrArg Subtype.val he)

include two in
theorem sent_card (k : ℕ) :
    Nat.card (Set.range (send (k := k) (B := B))) = Fintype.card B ^ sent k := by
  rw [Set.range_eq_univ.mpr (onto two k), Nat.card_eq_fintype_card,
    Fintype.card_setUniv, Fintype.card_fun, card_rows]

def code (k : ℕ) (B : Type) [AddCommGroup B] : Set (Vec k B) := { x | D x = 0 }

omit [Fintype B] in
theorem storage (hk : k ≥ 1) : StorageCode k (code k B) := by
  refine ⟨⟨0,D_zero⟩, ?_⟩
  intro i x hx y hy
  exact decode hk i x y (Eq.trans hx (Eq.symm hy))

include two in
theorem code_card (k : ℕ) :
    Nat.card (code k B) = Fintype.card B ^ stored k := by
  change Nat.card (Kernel k B) = _
  rw [Nat.card_eq_fintype_card]
  exact card_kernel two k

theorem stored_twice (k : ℕ) : stored k * 2 = 4^k + 2^k := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [stored, pow_succ]
    omega

theorem sent_twice (k : ℕ) : sent k * 2 = 4^k - 2^k := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [sent, pow_succ]
    omega

include two in
theorem exact_card (hk : k ≥ 1) :
    StorageCode k (code k B) ∧ Broadcast k (send (k := k) (B := B)) ∧
    Nat.card (code k B) ^ 2 = Fintype.card B ^ (4^k + 2^k) ∧
    Nat.card (Set.range (send (k := k) (B := B))) ^ 2 = Fintype.card B ^ (4^k - 2^k) := by
  refine ⟨storage hk, broadcast two hk, ?_, ?_⟩
  · rw [code_card two, ← pow_mul, stored_twice]
  · rw [sent_card two, ← pow_mul, sent_twice]

/-- Strings of m bits with componentwise addition modulo two. -/
abbrev Block (m : ℕ) := Fin m → ZMod 2

@[simp] theorem card_block (m : ℕ) : Fintype.card (Block m) = 2^m := by
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]

theorem bit_two : ∀ b : ZMod 2, b+b = 0 := by decide

theorem block_two (m) : ∀ x : Block m, x+x = 0 := fun x => funext fun i => bit_two (x i)

include two in
theorem image_card_nat (k : ℕ) :
    Nat.card (Image k B) = Fintype.card B ^ sent k := by
  rw [Nat.card_eq_fintype_card, card_image two]

/-- The binary rank formula in cardinality form. -/
theorem binary_rank (k : ℕ) :
    Nat.card (Image k (ZMod 2)) = 2 ^ ((4^k - 2^k) / 2) := by
  simpa only [ZMod.card, sent] using image_card_nat bit_two k

/-- The binary alphabet itself, with one bit per row. -/
theorem binary (hk : k ≥ 1) :
    StorageCode k (code k (ZMod 2)) ∧ Broadcast k (send (k := k) (B := ZMod 2)) ∧
    Nat.card (code k (ZMod 2)) ^ 2 = 2 ^ (4^k + 2^k) ∧
    Nat.card (Set.range (send (k := k) (B := ZMod 2))) ^ 2 = 2 ^ (4^k - 2^k) := by
  simpa only [ZMod.card] using exact_card bit_two hk

/-- The matching scheme on binary blocks of any length. -/
theorem binary_blocks (hk : k ≥ 1) (m : ℕ) :
    StorageCode k (code k (Block m)) ∧ Broadcast k (send (k := k) (B := Block m)) ∧
    Nat.card (code k (Block m)) ^ 2 = (2^m) ^ (4^k + 2^k) ∧
    Nat.card (Set.range (send (k := k) (B := Block m))) ^ 2 = (2^m) ^ (4^k - 2^k) := by
  simpa only [card_block] using exact_card (block_two m) hk

/-- Every alphabet of size 2^m has a relabeling by binary blocks.
The broadcast is a string of exactly (4^k - 2^k)/2 such blocks. -/
theorem attain {Q : Type} [Fintype Q] (hk : k ≥ 1) {m : ℕ}
    (hq : Fintype.card Q = 2^m) :
    ∃ (C : Set (V k → Q)) (L : (V k → Q) → Rows k → Block m),
      StorageCode k C ∧ Broadcast k L ∧
      Nat.card C ^ 2 = Fintype.card Q ^ (4^k + 2^k) ∧
      Nat.card (Set.range L) ^ 2 = Fintype.card Q ^ (4^k - 2^k) := by
  let e : Q ≃ Block m := Fintype.equivOfCardEq (hq.trans (card_block m).symm)
  let E : (V k → Q) ≃ Vec k (Block m) := Equiv.piCongrRight (fun _ => e)
  let C := E ⁻¹' code k (Block m)
  let L : (V k → Q) → Rows k → Block m := send ∘ E
  obtain ⟨hc,hl,hc',hl'⟩ := binary_blocks hk m
  have move (i : V k) (x y : V k → Q)
      (h : ∀ j, FoldAdj k i j → x j = y j) :
      ∀ j, FoldAdj k i j → E x j = E y j := fun j hj => congrArg e (h j hj)
  refine ⟨C,L,⟨?_,?_⟩,?_,?_,?_⟩
  · obtain ⟨x,hx⟩ := hc.1
    obtain ⟨y,rfl⟩ := E.surjective x
    exact ⟨y,hx⟩
  · intro i x hx y hy h
    exact e.injective (hc.2 i (E x) hx (E y) hy (move i x y h))
  · intro i x y hxy h
    exact e.injective (hl i (E x) (E y) hxy (move i x y h))
  · have eq : C ≃ code k (Block m) := E.subtypeEquiv (fun _ => Iff.rfl)
    rw [Nat.card_congr eq, hq, hc']
  · have eq : Set.range L = Set.range (send (k := k) (B := Block m)) := by
      rw [show L = send ∘ E from rfl, Set.range_comp, Set.range_eq_univ.mpr E.surjective,
        Set.image_univ]
    rw [eq, hq, hl']

#print axioms D_apply
#print axioms triangle
#print axioms square_zero
#print axioms card_kernel
#print axioms card_image
#print axioms basis_rows
#print axioms binary_rank
#print axioms binary
#print axioms binary_blocks
#print axioms attain

end Binary
end
end CubeBound
