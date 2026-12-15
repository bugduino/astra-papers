import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TautoSet


/-!
A conditional entropy inequality for a recursively defined graph.
The proof is for every polymatroid, including the joint entropies of discrete
random variables. The underlying ground set may have overlapping subsets.
-/
namespace CubeBound
noncomputable section
open Finset
variable {α ι : Type}

/-- Normalized monotone set function with diminishing returns. -/
structure Info (α : Type) where
  h : Set α → ℝ
  nil : h ∅ = 0
  mono : ∀ {A B}, A ⊆ B → h A ≤ h B
  dr : ∀ (T : Set α) {A B : Set α}, A ⊆ B → h (B ∪ T) - h B ≤ h (A ∪ T) - h A

namespace Info
variable (F : Info α)

/-- Conditional rank, or conditional entropy in the entropic case. -/
def c (T A : Set α) : ℝ := F.h (A ∪ T) - F.h A

@[simp] theorem cond_nil (A : Set α) : F.c A ∅ = F.h A := by simp [c, F.nil]
@[simp] theorem nil_cond (A : Set α) : F.c ∅ A = 0 := by simp [c]

theorem reduce (T : Set α) {A B : Set α} (e : A ⊆ B) :
    F.c T B ≤ F.c T A := F.dr T e

theorem upper (A B : Set α) : F.c A B ≤ F.h A := by
  simpa only [cond_nil] using F.reduce A (Set.empty_subset B)

theorem chain (A B C : Set α) : F.c (A ∪ B) C = F.c A C + F.c B (C ∪ A) := by
  simp only [c, Set.union_assoc]
  ring

theorem split (A B : Set α) : F.h (A ∪ B) = F.h A + F.c B A := by
  unfold c
  ring

theorem exchange (A B C : Set α) :
    F.c A C - F.c A (C ∪ B) = F.c B C - F.c B (C ∪ A) := by
  have E := F.chain A B C
  have D := F.chain B A C
  rw [Set.union_comm B A] at D
  linarith

theorem subadd (A B : Set α) : F.h (A ∪ B) ≤ F.h A + F.h B := by
  rw [F.split]
  exact add_le_add_left (F.upper B A) _

/-- Global conditioning preserves the hypotheses. -/
def given (B : Set α) : Info α where
  h := fun A => F.c A B
  nil := F.nil_cond B
  mono := by
    intro X Y e
    exact sub_le_sub_right (F.mono (Set.union_subset_union_right B e)) _
  dr := by
    intro T X Y e
    simp only [F.chain, add_sub_cancel_left]
    exact F.reduce T (Set.union_subset_union_right B e)

@[simp] theorem given_h (B A : Set α) : (F.given B).h A = F.c A B := rfl

@[simp] theorem given_c (B A C : Set α) :
    (F.given B).c A C = F.c A (B ∪ C) := by
  change F.c (C ∪ A) B - F.c C B = _
  rw [F.chain]
  ring

theorem subadd_all [Fintype ι] (X : ι → Set α) :
    F.h (⋃ i, X i) ≤ ∑ i, F.h (X i) := by
  classical
  have pieces (s : Finset ι) :
      F.h (⋃ i ∈ (s : Set ι), X i) ≤ ∑ i ∈ s, F.h (X i) := by
    induction s using Finset.induction_on with
    | empty => simp [F.nil]
    | @insert i s hi ih =>
      rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert hi]
      exact le_trans (F.subadd _ _) (add_le_add_left ih _)
  simpa using pieces Finset.univ

theorem two_packets {U V A B J K : Set α} (R U₀ : Set α)
    (a : A ⊆ U) (b : B ⊆ V) (j : J ⊆ V) (k : K ⊆ U) :
    F.c A (V ∪ U₀) + F.c B (U ∪ J) ≤
    F.h R - F.c R (U ∪ V) + F.c A (J ∪ R) + F.c B (K ∪ R) := by
  have h₁ := F.reduce A (show J ⊆ V ∪ U₀ from j.trans Set.subset_union_left)
  have h₂ := F.reduce B (show K ∪ R ⊆ (U ∪ J) ∪ R by tauto_set)
  have h₃ := F.upper R J
  have h₄ := F.reduce R (show J ∪ A ⊆ U ∪ J by tauto_set)
  have h₅ := F.reduce R (show (U ∪ J) ∪ B ⊆ U ∪ V by tauto_set)
  linarith only [h₁, h₂, h₃, h₄, h₅, F.exchange R A J, F.exchange R B (U ∪ J)]

end Info

end
end CubeBound

namespace CubeBound
noncomputable section
open Sum Finset
variable {α ι : Type}

/-- What a vertex sees, for data grouped into sets of joint coordinates. -/
def view (G : ι → Set ι) (X : ι → Set α) (i : ι) : Set α :=
  ⋃ j ∈ G i, X j

theorem view_sub (G : ι → Set ι) (X : ι → Set α) (i : ι) :
    view G X i ⊆ ⋃ j, X j := by
  intro z hz
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hz
  obtain ⟨_, hj'⟩ := Set.mem_iUnion.mp hj
  exact Set.mem_iUnion.mpr ⟨j, hj'⟩

/-- U and V have one extra vertex each. R has no extra vertex. -/
abbrev More (ι : Type) := Option ι ⊕ (Option ι ⊕ ι)
def pos (a : Option ι) : More ι := inl a
def neg (a : Option ι) : More ι := inr (inl a)
def mid (a : ι) : More ι := inr (inr a)

/-- Enlargement used in the proof. The two special vertices have
    all vertices on the opposite side as neighbors. -/
def extend (G : ι → Set ι) : More ι → Set (More ι)
  | inl none => Set.range neg
  | inr (inl none) => Set.range pos
  | inl (some i) => insert (mid i) (insert (neg none) ((fun j => neg (some j)) '' (G i)))
  | inr (inl (some i)) => insert (mid i) (insert (pos none) ((fun j => pos (some j)) '' (G i)))
  | inr (inr i) => insert (pos (some i)) (insert (neg (some i)) (mid '' (G i)))

def whole (U : Option ι → Set α) := U none ∪ ⋃ i, U (some i)
def side (G : ι → Set ι) (U : Option ι → Set α) (i : ι) :=
  U none ∪ view G (fun j => U (some j)) i

theorem part_sub (U : Option ι → Set α) (i : ι) : U (some i) ⊆ whole U :=
  (Set.subset_iUnion (fun j => U (some j)) i).trans Set.subset_union_right

theorem side_sub (G : ι → Set ι) (U : Option ι → Set α) (i : ι) :
    side G U i ⊆ whole U :=
  Set.union_subset_union_right _ (view_sub _ _ _)

section
variable (G : ι → Set ι) (X : More ι → Set α)
@[simp] theorem vp0 : view (extend G) X (pos none) = whole (X ∘ neg) := by
  simp only [view, pos, extend, Set.biUnion_range, Set.iUnion_option, whole, Function.comp_apply]

@[simp] theorem vn0 : view (extend G) X (neg none) = whole (X ∘ pos) := by
  simp only [view, neg, extend, Set.biUnion_range, Set.iUnion_option, whole, Function.comp_apply]

@[simp] theorem vp (i : ι) :
    view (extend G) X (pos (some i)) = side G (X ∘ neg) i ∪ X (mid i) := by
  simp only [view, pos, extend, side, Set.biUnion_insert, Set.biUnion_image, Function.comp_apply]
  rw [Set.union_comm]

@[simp] theorem vn (i : ι) :
    view (extend G) X (neg (some i)) = side G (X ∘ pos) i ∪ X (mid i) := by
  simp only [view, neg, extend, side, Set.biUnion_insert, Set.biUnion_image, Function.comp_apply]
  rw [Set.union_comm]

@[simp] theorem vm (i : ι) :
    view (extend G) X (mid i) =
    X (pos (some i)) ∪ (X (neg (some i)) ∪ view G (X ∘ mid) i) := by
  simp only [view, mid, extend, Set.biUnion_insert, Set.biUnion_image, Function.comp_apply]
end

/-- Conditional copies are available by instantiating the inequality on F.given. -/
def Half (α : Type) [Fintype ι] (G : ι → Set ι) : Prop :=
  ∀ (F : Info α) (X : ι → Set α),
  2 * F.h (⋃ i, X i) ≤ (∑ i, F.h (X i)) + ∑ i, F.c (X i) (view G X i)

end
end CubeBound

namespace CubeBound
noncomputable section
open Sum Finset
variable {α ι : Type} [Fintype ι] {G : ι → Set ι} (ih : Half α G)
    (F : Info α) (U V : Option ι → Set α) (R : ι → Set α)

theorem side_induction (ig : Half α G) :
    2 * F.c (whole U) (whole V) ≤ 2 * F.c (U none) (whole V)
      + (∑ i, F.c (U (some i)) (whole V ∪ U none))
      + ∑ i, F.c (U (some i)) (whole V ∪ side G U i) := by
  have E := ig (F.given (whole V ∪ U none)) (fun j => U (some j))
  simp only [Info.given_h, Info.given_c, Set.union_assoc] at E
  have D : F.c (whole U) (whole V) =
      F.c (U none) (whole V) + F.c (⋃ j, U (some j)) (whole V ∪ U none) :=
    F.chain _ _ _
  unfold side
  linarith only [D, E]

theorem across (G : ι → Set ι) :
    (∑ i, F.c (U (some i)) (whole V ∪ U none))
      + (∑ i, F.c (V (some i)) (whole U ∪ side G V i))
    ≤ (∑ i, F.h (R i)) - (∑ i, F.c (R i) (whole U ∪ whole V))
      + (∑ i, F.c (U (some i)) (side G V i ∪ R i))
      + (∑ i, F.c (V (some i)) (side G U i ∪ R i)) := by
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ =>
    F.two_packets (R i) (U none) (part_sub U i) (part_sub V i)
      (side_sub G V i) (side_sub G U i)

theorem side_bound (ig : Half α G) :
    F.c (whole U) (whole V) + F.c (whole V) (whole U) ≤
      F.c (U none) (whole V) + F.c (V none) (whole U) +
      (∑ i, F.h (R i)) - (∑ i, F.c (R i) (whole U ∪ whole V))
      + (∑ i, F.c (U (some i)) (side G V i ∪ R i))
      + (∑ i, F.c (V (some i)) (side G U i ∪ R i)) := by
  have E := across F V U R G
  rw [Set.union_comm (whole V) (whole U)] at E
  linarith only [E, across F U V R G, side_induction F U V ig, side_induction F V U ig]

theorem mid_bound (ig : Half α G) :
    2 * F.c (⋃ i, R i) (whole U ∪ whole V) ≤
      (∑ i, F.c (R i) (whole U ∪ whole V)) +
      ∑ i, F.c (R i) (U (some i) ∪ (V (some i) ∪ view G R i)) := by
  have E := ig (F.given (whole U ∪ whole V)) R
  simp only [Info.given_h, Info.given_c] at E
  refine le_trans E (add_le_add_left (Finset.sum_le_sum ?_) _)
  intro i _
  exact F.reduce _ (by
    have hu := part_sub U i
    have hv := part_sub V i
    tauto_set)

theorem distribute (P Q Z : Set α) :
    2 * F.h (P ∪ Q ∪ Z) =
      F.h P + F.h Q + F.c P Q + F.c Q P + 2 * F.c Z (P ∪ Q) := by
  have E := F.split Q P
  rw [Set.union_comm Q P] at E
  linarith only [E, F.split P Q, F.split (P ∪ Q) Z]

theorem whole_bound :
    F.h (whole U) ≤ F.h (U none) + ∑ i, F.h (U (some i)) := by
  exact le_trans (F.subadd _ _) (add_le_add_left (F.subadd_all (fun i => U (some i))) _)

theorem extend_half (ig : Half α G) : Half α (extend G) := by
  intro H X
  let P := X ∘ pos
  let Q := X ∘ neg
  let Z := X ∘ mid
  have whole_eq : (⋃ j, X j) = whole P ∪ whole Q ∪ ⋃ i, Z i := by
    rw [Set.iUnion_sum, Set.iUnion_sum, Set.iUnion_option, Set.iUnion_option]
    exact (Set.union_assoc _ _ _).symm
  rw [whole_eq, distribute]
  simp only [Fintype.sum_sum_type, Fintype.sum_option]
  change H.h (whole P) + H.h (whole Q) + H.c (whole P) (whole Q) +
      H.c (whole Q) (whole P) + 2 * H.c (⋃ i, Z i) (whole P ∪ whole Q) ≤
      H.h (P none) + (∑ i, H.h (P (some i))) +
        (H.h (Q none) + (∑ i, H.h (Q (some i))) + ∑ i, H.h (Z i)) +
      (H.c (P none) (view (extend G) X (pos none)) +
        (∑ i, H.c (P (some i)) (view (extend G) X (pos (some i)))) +
        (H.c (Q none) (view (extend G) X (neg none)) +
        (∑ i, H.c (Q (some i)) (view (extend G) X (neg (some i)))) +
        ∑ i, H.c (Z i) (view (extend G) X (mid i))))
  simp only [vp0, vn0, vp, vn, vm]
  have E := side_bound H P Q Z ig
  have D := mid_bound H P Q Z ig
  have B := whole_bound H P
  have C := whole_bound H Q
  simp only [P, Q, Z, Function.comp_apply] at *
  linarith only [E, D, B, C]

end
end CubeBound


/-!
Project bit pairs 00 and 11 to opposite signs, and 01 and 10 to zero.
Words with all zero signs are the exceptional class. To identify the
zero layer with the middle copy in the induction, reverse the remaining
signs when a zero is prepended.
-/

namespace CubeBound
noncomputable section
open Sum
variable {ι α : Type}

def Nodes : ℕ → Type
  | 0 => Empty
  | s+1 => More (Nodes s)

def nodesFinite : (s : ℕ) → Fintype (Nodes s)
  | 0 => inferInstanceAs (Fintype Empty)
  | s+1 => by
    letI := nodesFinite s
    exact inferInstanceAs (Fintype (More (Nodes s)))

attribute [instance] nodesFinite

def Hood : (s : ℕ) → Nodes s → Set (Nodes s)
  | 0 => fun i => Empty.elim i
  | s+1 => extend (Hood s)

theorem nodes_half (α : Type) (s : ℕ) : Half α (Hood s) := by
  induction s with
  | zero =>
    intro H X
    letI : IsEmpty (Nodes 0) := inferInstanceAs (IsEmpty Empty)
    simp [H.nil]
  | succ s ih => exact extend_half ih

def mirror (f : ι → ι) : More ι → More ι
  | inl a => neg (a.map f)
  | inr (inl a) => pos (a.map f)
  | inr (inr i) => mid (f i)

def swapSigns : (s : ℕ) → Nodes s → Nodes s
  | 0 => id
  | s+1 => mirror (swapSigns s)

theorem swap_twice (s : ℕ) : Function.Involutive (swapSigns s) := by
  induction s with
  | zero => intro i; rfl
  | succ s ih =>
    intro i
    change More (Nodes s) at i
    rcases i with (_ | ⟨i⟩) | ((_ | ⟨i⟩) | i) <;>
      simp [swapSigns, mirror, neg, pos, mid, ih _]

theorem mirror_mem {G : ι → Set ι} {f : ι → ι}
    (iso : ∀ {i j}, j ∈ G i → f j ∈ G (f i)) {a b : More ι}
    (h : b ∈ extend G a) : mirror f b ∈ extend G (mirror f a) := by
  rcases a with (_ | ⟨a⟩) | ((_ | ⟨a⟩) | a) <;>
    rcases b with (_ | ⟨b⟩) | ((_ | ⟨b⟩) | b) <;>
    simp [mirror, pos, neg, mid, extend, Set.mem_range] at * <;>
    first | exact iso h | exact congrArg f h

theorem swap_mem (s : ℕ) {i j : Nodes s} (h : j ∈ Hood s i) :
    swapSigns s j ∈ Hood s (swapSigns s i) := by
  induction s with
  | zero => exact h
  | succ s ih => exact mirror_mem (fun e => ih e) h

abbrev PairBit := Bool × Bool

/-- An arbitrary extra alphabet at the end is ignored. -/
def Word (α : Type) : ℕ → Type
  | 0 => α
  | s+1 => PairBit × Word α s

def wordFinite (α : Type) [Fintype α] : (s : ℕ) → Fintype (Word α s)
  | 0 => inferInstanceAs (Fintype α)
  | s+1 => by
    letI := wordFinite α s
    exact inferInstanceAs (Fintype (PairBit × Word α s))

attribute [instance] wordFinite

def agrees (a b : PairBit) : ℕ :=
  (if a.1 = b.1 then 1 else 0) + (if a.2 = b.2 then 1 else 0)

def same : (s : ℕ) → Word α s → Word α s → ℕ
  | 0, _, _ => 0
  | s+1, x, y => agrees x.1 y.1 + same s x.2 y.2

def addPair (f : ι → ι) (p : PairBit) (a : Option ι) : Option (More ι) :=
  if p.1 = p.2 then
    if p.1 then some (pos a) else some (neg a)
  else a.map (mid ∘ f)

def label : (s : ℕ) → Word α s → Option (Nodes s)
  | 0, _ => none
  | s+1, x => addPair (swapSigns s) x.1 (label s x.2)

theorem prefix_opp (f : ι → ι) (p q : PairBit) (i : Option ι) (h : agrees p q = 0) :
    addPair f q (i.map f) = (addPair f p i).map (mirror f) := by
  rcases p with ⟨_|_, _|_⟩ <;> rcases q with ⟨_|_, _|_⟩ <;>
    simp [agrees, addPair, mirror, pos, neg, mid, Function.comp_def] at *

theorem label_opp (s : ℕ) {x y : Word α s} (h : same s x y = 0) :
    label s y = (label s x).map (swapSigns s) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [same, Nat.add_eq_zero_iff] at h
    rw [label, label, ih h.2, swapSigns]
    exact prefix_opp _ _ _ _ h.1

theorem pair_zero {G : ι → Set ι} {f : ι → ι}
    (iso : ∀ {i j}, j ∈ G i → f j ∈ G (f i))
    {p q : PairBit} (h : agrees p q = 0)
    {a b : Option ι} (near : ∀ {i j}, a = some i → b = some j → j ∈ G i)
    {i j : More ι} (hi : addPair f p a = some i) (hj : addPair f q b = some j) :
    j ∈ extend G i := by
  rcases p with ⟨_|_, _|_⟩ <;> rcases q with ⟨_|_, _|_⟩ <;>
    simp [agrees, addPair, Function.comp_def] at h hi hj
  all_goals
    cases a <;> cases b <;> simp [pos, neg, mid] at hi hj <;> subst i <;> subst j <;>
      simp [extend, pos, neg, mid, Set.mem_range];
      first | exact near rfl rfl | exact iso (near rfl rfl)

theorem pair_one {G : ι → Set ι} {f : ι → ι} (inv : Function.Involutive f)
    {p q : PairBit} (h : agrees p q = 1)
    {a : Option ι} {i j : More ι} (hi : addPair f p a = some i)
    (hj : addPair f q (a.map f) = some j) :
    j ∈ extend G i := by
  rcases p with ⟨_|_, _|_⟩ <;> rcases q with ⟨_|_, _|_⟩ <;>
    simp [agrees, addPair, Function.comp_def] at h hi hj
  all_goals
    cases a <;> simp [pos, neg, mid, inv _] at hi hj; subst i; subst j;
      simp [extend, pos, neg, mid, Set.mem_range, inv _]

theorem map_near (s : ℕ) {x y : Word α s} (h : same s x y ≤ 1) {i j : Nodes s}
    (hi : label s x = some i) (hj : label s y = some j) : j ∈ Hood s i := by
  induction s with
  | zero => cases hi
  | succ s ih =>
    rw [same] at h
    rw [label] at hi hj
    rcases Nat.eq_zero_or_pos (agrees x.1 y.1) with m|m
    · have l : same s x.2 y.2 ≤ 1 := by rw [m, zero_add] at h; exact h
      exact pair_zero (fun e => swap_mem s e) m (ih l) hi hj
    · have l : same s x.2 y.2 = 0 := by omega
      have m' : agrees x.1 y.1 = 1 := by omega
      rw [label_opp _ l] at hj
      exact pair_one (swap_twice s) m' hi hj

end
end CubeBound


/-!
Count the exceptional words and prove the recovery bound. A ground
element represents an entire message, so a change of block length only
changes the choice of entropy units.
-/

namespace CubeBound
noncomputable section
open Finset
variable {ι α : Type}

def fiber (p : α → ι) (i : ι) : Set α := {x | p x = i}

theorem sum_fibers [Fintype ι] [Fintype α] (p : α → ι) (F : ι → Info α) :
    ∑ i, (F i).h (fiber p i) ≤ ∑ x, (F (p x)).h {x} := by
  classical
  let X (i : ι) (x : α) : Set α := if p x = i then {x} else ∅
  have E (i : ι) : fiber p i = ⋃ x, X i x := by
    ext x
    simp [fiber, X, Set.mem_ite_empty_right]
  have D (i : ι) (x : α) : (F i).h (X i x) =
      if p x = i then (F i).h {x} else 0 := by
    by_cases h : p x = i <;> simp [X, h, (F i).nil]
  calc
    _ ≤ ∑ i, ∑ x, (F i).h (X i x) := sum_le_sum fun i _ => by
      rw [E]
      exact (F i).subadd_all _
    _ = _ := by
      rw [sum_comm]
      simp only [D, Fintype.sum_ite_eq]

theorem half_grouped [Fintype ι] [Fintype α]
    {G : ι → Set ι} (h : Half α G) (F : Info α) (p : α → Option ι) :
    2 * F.h Set.univ ≤ (∑ x, F.h {x}) +
    ∑ x, (match p x with
    | none => F.h {x}
    | some i => F.c {x} (fiber p none ∪ view G (fun j => fiber p (some j)) i)) := by
  let Z := fiber p none
  let X (i : ι) := fiber p (some i)
  let A : Option ι → Info α
    | none => F
    | some i => F.given (Z ∪ view G X i)
  have E : Z ∪ ⋃ i, X i = Set.univ := by
    ext x
    cases C : p x <;> simp [Z, X, fiber, C]
  have H := h (F.given Z) X
  simp only [Info.given_h, Info.given_c] at H
  have B : (∑ i, F.c (X i) Z) ≤ ∑ i, F.h (X i) :=
    sum_le_sum fun i _ => F.upper (X i) Z
  have C := sum_fibers p (fun _ => F)
  have D := sum_fibers p A
  rw [Fintype.sum_option] at C D
  have L : (∑ x, (A (p x)).h {x}) = ∑ x, (match p x with
    | none => F.h {x}
    | some i => F.c {x} (Z ∪ view G X i)) := by
    apply sum_congr rfl
    intro x _
    cases p x <;> rfl
  rw [L] at D
  change F.h Z + ∑ i, F.h (X i) ≤ _ at C
  change F.h Z + ∑ i, F.c (X i) (Z ∪ view G X i) ≤ _ at D
  rw [← E, F.split]
  linarith only [B, C, D, H]

variable (α : Type) [Fintype α]

theorem word_count (s : ℕ) :
    Fintype.card (Word α s) = 4^s * Fintype.card α := by
  induction s with
  | zero => rw [pow_zero, one_mul]; rfl
  | succ s ih =>
    change Fintype.card (PairBit × Word α s) = _
    rw [Fintype.card_prod, ih, pow_succ]
    simp only [PairBit, Fintype.card_prod, Fintype.card_bool]
    ring

theorem isNone_map {A B : Type} (f : A → B) (o : Option A) :
    (o.map f).isNone = o.isNone := by cases o <;> rfl

theorem exceptional_count (s : ℕ) :
    (∑ x : Word α s, if (label s x).isNone then (1:ℝ) else 0) =
    2^s * Fintype.card α := by
  induction s with
  | zero =>
    change (∑ _ : α, (1:ℝ)) = _
    simp
  | succ s ih =>
    change (∑ x : PairBit × Word α s, if (addPair (swapSigns s) x.1
      (label s x.2)).isNone then (1:ℝ) else 0) = _
    simp only [PairBit, Fintype.sum_prod_type, Fintype.sum_bool, addPair]
    simp only [Bool.true_eq_false, Bool.false_eq_true, if_true, if_false,
      Option.isNone_some, isNone_map, sum_const_zero]
    rw [ih, pow_succ]
    ring

/-- If every singleton has rank at most one, and is recoverable given
the words agreeing in at most one paired bit, this is a bound on total
rank. The last alphabet has no influence on the required agreement. -/
theorem cube_bound (s : ℕ) (F : Info (Word α s))
    (cap : ∀ x, F.h {x} ≤ 1)
    (recover : ∀ x, F.c {x} {y | same s x y ≤ 1} = 0) :
    2 * F.h Set.univ ≤ (4^s + 2^s) * Fintype.card α := by
  apply (half_grouped (nodes_half _ s) F (label s)).trans
  rw [add_mul]
  apply add_le_add
  · have A := sum_le_sum (s := univ) (fun x _ => cap x)
    simpa [word_count] using A
  · rw [← exceptional_count]
    apply sum_le_sum
    intro x _
    cases C : label s x with
    | none => exact cap x
    | some i =>
      change F.c {x} _ ≤ 0
      refine le_trans (F.reduce _ ?_) (le_of_eq (recover x))
      intro y hy
      cases D : label s y with
      | none => exact Or.inl D
      | some j =>
        exact Or.inr (Set.mem_iUnion.mpr ⟨j,
          Set.mem_iUnion.mpr ⟨map_near s hy C D, D⟩⟩)

#print axioms cube_bound

end
end CubeBound


/-!
Finite uniform sample spaces. We work in nats, omit the factor 1/|Ω|,
and subtract the common constant |Ω| log |Ω|. Only differences of this
quantity will matter. The proof of diminishing returns is the log score
inequality, including the case of labels with zero probability.
-/

namespace CubeBound
noncomputable section
namespace Uniform
open Finset Real
open scoped Classical
variable {Ω α β δ : Type} [Fintype Ω]

def freq (f : Ω → α) (a : α) : ℝ := ((univ.filter fun x => f x = a).card : ℝ)

def ent (f : Ω → α) : ℝ := ∑ x, -log (freq f (f x))

def joint (f : Ω → α) (g : Ω → β) (x : Ω) : α × β := (f x, g x)

theorem freq_nonneg (f : Ω → α) (a : α) : 0 ≤ freq f a := Nat.cast_nonneg _

theorem freq_pos (f : Ω → α) (x : Ω) : 0 < freq f (f x) := by
  apply Nat.cast_pos.mpr
  exact card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

theorem freq_eq (f : Ω → α) (a : α) :
    freq f a = ∑ x, if f x = a then 1 else 0 := by
  simp only [freq, sum_boole]

theorem weighted [Fintype α] (f : Ω → α) (w : α → ℝ) :
    ∑ a, freq f a * w a = ∑ x, w (f x) := by
  simp only [freq_eq, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  simp only [Fintype.sum_ite_eq]

theorem marginal [Fintype β] (f : Ω → α) (g : Ω → β) (a : α) :
    ∑ b, freq (joint f g) (a,b) = freq f a := by
  simp only [freq_eq, joint, Prod.mk.injEq]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  by_cases e : f x = a <;> simp [e]

theorem ent_mono (f : Ω → α) (g : Ω → β)
    (h : ∀ x y, g x = g y → f x = f y) : ent f ≤ ent g := by
  refine sum_le_sum fun x _ => neg_le_neg (log_le_log (freq_pos g x) ?_)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro y hy
  exact mem_filter.mpr ⟨mem_univ _, h y x (mem_filter.mp hy).2⟩

theorem ent_eq (f : Ω → α) (g : Ω → β)
    (h : ∀ x y, f x = f y ↔ g x = g y) : ent f = ent g :=
  le_antisymm (ent_mono f g fun x y => (h x y).mpr)
    (ent_mono g f fun x y => (h x y).mp)

theorem ent_inj (f : Ω → α) (h : Function.Injective f) : ent f = 0 := by
  have E (x : Ω) : freq f (f x) = 1 := by
    simp [freq_eq, h.eq_iff]
  simp [ent, E]

theorem ent_const : ent (fun _ : Ω => ()) =
    -((Fintype.card Ω : ℝ) * log (Fintype.card Ω)) := by
  simp [ent, freq]

variable [Fintype α] [Fintype β]

theorem score_mass (f : Ω → α) (g : Ω → β) (p : α → β → ℝ)
    (nn : ∀ a b, 0 ≤ p a b) (mass : ∀ a, ∑ b, p a b ≤ 1) :
    ∑ x, p (f x) (g x) * freq f (f x) / freq (joint f g) (joint f g x)
      ≤ (Fintype.card Ω : ℝ) := by
  let w (e : α × β) := p e.1 e.2 * freq f e.1 / freq (joint f g) e
  change ∑ x, w (joint f g x) ≤ _
  rw [← weighted, Fintype.sum_prod_type]
  calc
    _ ≤ ∑ a, freq f a * 1 := by
      refine sum_le_sum fun a _ => ?_
      calc
        _ ≤ ∑ b, p a b * freq f a := by
          refine sum_le_sum fun b _ => ?_
          dsimp only [w]
          by_cases h : freq (joint f g) (a,b) = 0
          · rw [h, zero_mul]
            exact mul_nonneg (nn a b) (freq_nonneg f a)
          · rw [mul_div_cancel₀ _ h]
        _ ≤ _ := by
          rw [← sum_mul, mul_comm (freq f a)]
          exact mul_le_mul_of_nonneg_right (mass a) (freq_nonneg _ _)
    _ = _ := by
      rw [weighted f (fun _ => 1)]
      simp

theorem log_score (f : Ω → α) (g : Ω → β) (p : α → β → ℝ)
    (nn : ∀ a b, 0 ≤ p a b) (mass : ∀ a, ∑ b, p a b ≤ 1)
    (observed : ∀ x, 0 < p (f x) (g x)) :
    ent (joint f g) - ent f ≤ ∑ x, -log (p (f x) (g x)) := by
  let r (x : Ω) := p (f x) (g x) * freq f (f x) / freq (joint f g) (joint f g x)
  have e : ∑ x, (r x - 1) ≤ 0 := by
    rw [sum_sub_distrib, sub_nonpos]
    simpa using score_mass f g p nn mass
  rw [← sub_nonpos, ent, ent, ← sum_sub_distrib, ← sum_sub_distrib]
  refine le_trans (sum_le_sum fun x _ => ?_) e
  have a := observed x
  have b := freq_pos f x
  have c := freq_pos (joint f g) x
  have h := log_le_sub_one_of_pos (show 0 < r x from div_pos (mul_pos a b) c)
  dsimp only [r] at h ⊢
  rw [log_div (mul_pos a b).ne' c.ne', log_mul a.ne' b.ne'] at h
  linarith only [h]

theorem cond_cap [Nonempty β] (f : Ω → α) (g : Ω → β) :
    ent (joint f g) - ent f ≤ (Fintype.card Ω : ℝ) * log (Fintype.card β) := by
  have B : 0 < (Fintype.card β : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h := log_score f g (fun _ _ => (Fintype.card β : ℝ)⁻¹)
    (fun _ _ => (inv_pos.mpr B).le)
    (fun _ => by simp [mul_inv_cancel₀ B.ne'])
    (fun _ => inv_pos.mpr B)
  simpa [log_inv] using h

theorem ent_cap [Nonempty α] (f : Ω → α) :
    ent f + (Fintype.card Ω : ℝ) * log (Fintype.card Ω)
    ≤ (Fintype.card Ω : ℝ) * log (Fintype.card α) := by
  have h := cond_cap (fun _ : Ω => ()) f
  rw [ent_const, sub_neg_eq_add, ent_eq _ f (fun x y => by simp [joint])] at h
  exact h

theorem diminishing [Fintype δ] (f : Ω → α) (g : Ω → β) (q : Ω → δ)
    (d : α → δ) (e : ∀ x, d (f x) = q x) :
    ent (joint f g) - ent f ≤ ent (joint q g) - ent q := by
  let p (a : α) (b : β) := freq (joint q g) (d a,b) / freq q (d a)
  have nn (a b) : 0 ≤ p a b := div_nonneg (freq_nonneg _ _) (freq_nonneg _ _)
  have mass (a) : ∑ b, p a b ≤ 1 := by
    dsimp only [p]
    rw [← sum_div, marginal]
    by_cases h : freq q (d a) = 0
    · simp [h]
    · rw [div_self h]
  have observed (x) : 0 < p (f x) (g x) := by
    dsimp only [p]
    rw [e]
    exact div_pos (freq_pos (joint q g) x) (freq_pos q x)
  apply (log_score f g p nn mass observed).trans
  rw [ent, ent, ← sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  dsimp only [p]
  rw [e]
  change -log (freq (joint q g) (joint q g x) / freq q (q x)) ≤ _
  rw [log_div (freq_pos _ _).ne' (freq_pos _ _).ne']
  linarith

end Uniform
end
end CubeBound

/-!
Every deterministic zero-error encoder induces the required set function.
The proof works with arbitrary finite message and hint alphabets.
-/

namespace CubeBound
noncomputable section
namespace Uniform
open Finset Real
open scoped Classical
variable {ι β γ : Type} (C : (ι → β) → γ)

def mask (S : Set ι) (x : ι → β) (i : ι) := if i ∈ S then some (x i) else none
def obs (S : Set ι) : (ι → β) → γ × (ι → Option β) := joint C (mask S)

theorem obs_eq (S : Set ι) (x y : ι → β) :
    obs C S x = obs C S y ↔ C x = C y ∧ ∀ i ∈ S, x i = y i := by
  simp only [obs, joint, Prod.mk.injEq]
  apply and_congr_right
  intro _
  constructor
  · intro h i hi
    simpa [mask, hi] using congrFun h i
  · intro h
    funext i
    by_cases e : i ∈ S
    · simp [mask, e, h i e]
    · simp [mask, e]

theorem forget {A B : Set ι} (h : A ⊆ B) :
    ∃ d : γ × (ι → Option β) → γ × (ι → Option β),
      ∀ x, d (obs C B x) = obs C A x := by
  refine ⟨fun z => (z.1, fun i => if i ∈ A then z.2 i else none), ?_⟩
  intro x
  refine Prod.ext ?_ ?_
  · rfl
  funext i
  by_cases e : i ∈ A
  · simp [obs, joint, mask, e, h e]
  · simp [obs, joint, mask, e]

variable [Fintype ι] [Fintype β]
theorem obs_union (A T : Set ι) :
    ent (obs C (A ∪ T)) = ent (joint (obs C A) (obs C T)) := by
  apply ent_eq
  intro x y
  simp only [joint, Prod.mk.injEq, obs_eq, Set.mem_union]
  constructor
  · rintro ⟨h, p⟩
    exact ⟨⟨h, fun i e => p i (.inl e)⟩, ⟨h, fun i e => p i (.inr e)⟩⟩
  · rintro ⟨⟨h,p⟩, ⟨_,q⟩⟩
    exact ⟨h, fun i e => e.elim (p i) (q i)⟩

theorem obs_nil : ent (obs C ∅) = ent C := by
  apply ent_eq
  intro x y
  simp [obs_eq]

theorem obs_all : ent (obs C Set.univ) = 0 := by
  apply ent_inj
  intro x y h
  exact funext fun i => ((obs_eq _ _ _ _).mp h).2 i (Set.mem_univ _)

theorem obs_singleton (i : ι) :
    ent (obs C {i}) = ent (joint C fun x => x i) := by
  apply ent_eq
  intro x y
  simp [obs_eq, joint]

variable [Fintype γ]
def posterior (L : ℝ) (hp : 0 < L) : Info ι where
  h := fun S => (ent (obs C S) - ent C) / L
  nil := by rw [obs_nil, sub_self, zero_div]
  mono := by
    intro A B e
    apply div_le_div_of_nonneg_right _ hp.le
    apply sub_le_sub_right
    apply ent_mono
    intro x y h
    rw [obs_eq] at h ⊢
    exact ⟨h.1, fun i m => h.2 i (e m)⟩
  dr := by
    intro T A B e
    obtain ⟨d,hd⟩ := forget C e
    rw [← sub_div, ← sub_div, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right,
      obs_union, obs_union]
    apply div_le_div_of_nonneg_right _ hp.le
    exact diminishing (obs C B) (obs C T) (obs C A) d hd

theorem posterior_cap [Nonempty β] (L : ℝ) (hp : 0 < L)
    (h : L = (Fintype.card (ι → β) : ℝ) * log (Fintype.card β)) (i : ι) :
    (posterior C L hp).h {i} ≤ 1 := by
  change (ent (obs C {i}) - ent C) / L ≤ 1
  rw [obs_singleton, div_le_iff₀ hp, one_mul, h]
  exact cond_cap C (fun x => x i)

theorem posterior_recover (L : ℝ) (hp : 0 < L) (S : Set ι) (i : ι)
    (r : ∀ x y, C x = C y → (∀ j ∈ S, x j = y j) → x i = y i) :
    (posterior C L hp).c {i} S = 0 := by
  have E : ent (obs C (S ∪ {i})) = ent (obs C S) := by
    apply ent_eq
    intro x y
    rw [obs_eq, obs_eq]
    constructor
    · rintro ⟨h, p⟩
      exact ⟨h,fun j e => p j (.inl e)⟩
    · rintro ⟨h, p⟩
      refine ⟨h,?_⟩
      intro j m
      rcases m with e|e
      · exact p j e
      · obtain rfl : j = i := e
        exact r x y h p
  simp only [Info.c, posterior, E, sub_self]

theorem posterior_total (L : ℝ) (hp : 0 < L) :
    (posterior C L hp).h Set.univ = -ent C / L := by
  simp only [posterior, obs_all, zero_sub]

end Uniform
end
end CubeBound


namespace CubeBound
noncomputable section
open Real Uniform
variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

/-- Every hint shared by two inputs must allow no ambiguity at any
position where the visible symbols agree. It may discard any visible
symbols, for example an unpaired final bit can reduce the visible set. -/
def Decodes (s : ℕ) (C : (Word α s → β) → γ) : Prop :=
  ∀ (i : Word α s) (x y : Word α s → β),
  C x = C y → (∀ j, same s i j ≤ 1 → x j = y j) → x i = y i

theorem hint_log_bound (s : ℕ) (C : (Word α s → β) → γ)
    (b : 1 < Fintype.card β) (dec : Decodes s C) :
    (4^s - 2^s : ℝ) * Fintype.card α * log (Fintype.card β)
      ≤ 2 * log (Fintype.card γ) := by
  classical
  letI : Nonempty β := Fintype.card_pos_iff.mp (by omega)
  letI : Nonempty γ := ⟨C (fun _ => Classical.arbitrary β)⟩
  let N := (Fintype.card (Word α s → β) : ℝ)
  let L := N * log (Fintype.card β)
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hb : 1 < (Fintype.card β : ℝ) := by exact_mod_cast b
  have hp : 0 < L := mul_pos hn (log_pos hb)
  have B := cube_bound α s (posterior C L hp) (posterior_cap C L hp rfl)
    (fun i => posterior_recover C L hp _ i (dec i))
  rw [posterior_total, ← mul_div_assoc, div_le_iff₀ hp] at B
  have T : log N = 4^s * (Fintype.card α : ℝ) * log (Fintype.card β) := by
    dsimp only [N]
    rw [Fintype.card_fun, Nat.cast_pow, log_pow, word_count]
    simp
  have A : ent C + N * log N ≤ N * log (Fintype.card γ) := ent_cap C
  rw [T] at A
  apply le_of_mul_le_mul_left _ hn
  dsimp only [L] at B
  linarith only [A, B]

/-- A cardinality statement, with the factor of two cleared by squaring.
For an even-dimensional cube take α = Unit. For odd take α = Bool. -/
theorem hint_bound (s : ℕ) (C : (Word α s → β) → γ)
    (b : 1 < Fintype.card β) (dec : Decodes s C) :
    Fintype.card β ^ ((4^s - 2^s) * Fintype.card α) ≤ Fintype.card γ ^ 2 := by
  have hb : 0 < (Fintype.card β : ℝ) := Nat.cast_pos.mpr (by omega)
  letI : Nonempty β := Fintype.card_pos_iff.mp (by omega)
  letI : Nonempty γ := ⟨C (fun _ => Classical.arbitrary β)⟩
  have hg : 0 < (Fintype.card γ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have le : (2:ℕ)^s ≤ 4^s := Nat.pow_le_pow_left (by decide) _
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_pow, Nat.cast_pow, ← log_le_log_iff (pow_pos hb _) (pow_pos hg _),
    log_pow, log_pow, Nat.cast_mul, Nat.cast_sub le]
  simpa using hint_log_bound s C b dec

#print axioms hint_bound
end
end CubeBound
