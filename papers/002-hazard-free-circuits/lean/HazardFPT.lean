import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
Hazard-free compilation with a parameter bound.
A circuit is an expression with maximal sharing. Its cost counts distinct
subexpressions, including constants and signed input literals.
A gate with label true is OR. The other gate is AND.
-/
namespace Hazard
open Finset
noncomputable section
open Classical

variable {I : Type}

abbrev Word (I : Type) := I → Option Bool
abbrev Req (I : Type) := Bool → Word I → Prop

inductive E (I : Type) where
  | con (v : Bool)
  | lit (i : I) (a : Bool)
  | gate (b : Bool) (x y : E I)

/-- Input bit needed for literal of sign a to output v. -/
def need (a v : Bool) := if a then v else !v

@[simp] theorem need_need (a v : Bool) : need a (need a v) = v := by
  cases a <;> cases v <;> rfl

theorem need_flip (a v : Bool) : need a (!v) = !(need a v) := by
  cases a <;> cases v <;> rfl

@[simp] theorem need_neg (a v : Bool) : need (!a) v = !(need a v) := by
  cases a <;> cases v <;> rfl

theorem bool_opp {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

theorem need_iff (a u v : Bool) : need a u = v ↔ u = need a v := by
  cases a <;> cases u <;> cases v <;> decide

def pair (b x y : Bool) : Bool := if b then x || y else x && y

theorem pair_spec (b x y v : Bool) :
    pair b x y = v ↔ if v = b then (x = v ∨ y = v) else (x = v ∧ y = v) := by
  cases b <;> cases x <;> cases y <;> cases v <;> decide

def E.eval : E I → (I → Bool) → Bool
  | .con v, _ => v
  | .lit i a, x => need a (x i)
  | .gate b p q, x => pair b (p.eval x) (q.eval x)

/-- A missing bit is none. Forcing one gate input suffices at the
controlling value. At the opposite value both inputs are needed. -/
def E.stable : E I → Word I → Bool → Prop
  | .con a, _, v => a = v
  | .lit i a, w, v => w i = some (need a v)
  | .gate b p q, w, v =>
    if v = b then p.stable w v ∨ q.stable w v
    else p.stable w v ∧ q.stable w v

def Ext (w : Word I) (x : I → Bool) : Prop :=
  ∀ i b, w i = some b → x i = b

theorem stable_sound (e : E I) (w : Word I) (x : I → Bool) (v : Bool)
    (hw : Ext w x) (h : e.stable w v) : e.eval x = v := by
  induction e with
  | con b => exact h
  | lit i a =>
    exact (need_iff a _ v).mpr (hw i _ h)
  | gate b p q ih jh =>
    rw [E.eval, pair_spec]
    rw [E.stable] at h
    by_cases hcase : v = b <;> [rw [if_pos hcase] at h ⊢; rw [if_neg hcase] at h ⊢]
    · exact h.imp ih jh
    · exact ⟨ih h.1, jh h.2⟩

def E.nodes : E I → Finset (E I)
  | .con a => {.con a}
  | .lit i a => {.lit i a}
  | .gate b x y => insert (.gate b x y) (x.nodes ∪ y.nodes)

def E.size (e : E I) := e.nodes.card

/-- Count a shared library only once. -/
def E.extra (e : E I) (B : Finset (E I)) := (e.nodes \ B).card

def Can (B : Finset (E I)) (R : Req I) (k : ℕ) : Prop :=
  ∃ e : E I, e.extra B ≤ k ∧ ∀ v w, R v w → e.stable w v

variable {B : Finset (E I)} {R P Q : Req I} {k l : ℕ}

theorem Can.limit (h : Can B R k) (hle : k ≤ l) : Can B R l := by
  obtain ⟨e,he,h⟩ := h
  exact ⟨e,he.trans hle,h⟩

theorem Can.weaken (h : Can B R k) (hw : ∀ v w, P v w → R v w) : Can B P k := by
  obtain ⟨e,he,h⟩ := h
  exact ⟨e,he,fun v w hp => h v w (hw v w hp)⟩

theorem extra_le_size (e : E I) (B : Finset (E I)) : e.extra B ≤ e.size :=
  card_le_card sdiff_subset

theorem gate_cost (b : Bool) (e f : E I) (B : Finset (E I)) :
    (E.gate b e f).extra B ≤ e.extra B + f.extra B + 1 := by
  unfold E.extra
  rw [E.nodes]
  apply le_trans _ (Nat.add_le_add_right
    (card_union_le (e.nodes \ B) (f.nodes \ B)) 1)
  apply le_trans _ (card_insert_le (E.gate b e f) _)
  apply card_le_card
  intro z hz
  simp only [mem_sdiff, mem_insert, mem_union] at hz ⊢
  rcases hz with ⟨rfl | (h | h),hn⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨h,hn⟩)
  · exact Or.inr (Or.inr ⟨h,hn⟩)

/-- One party may split privately and preserve all inputs of the other. -/
theorem Can.split (b : Bool) (hp : Can B P k) (hq : Can B Q l)
    (h : ∀ v w, R v w → if v = b then P v w ∨ Q v w else P v w ∧ Q v w) :
    Can B R (k+l+1) := by
  obtain ⟨e,he,hs⟩ := hp
  obtain ⟨f,hf,ht⟩ := hq
  refine ⟨E.gate b e f, (gate_cost b e f B).trans ?_, ?_⟩
  · omega
  intro v w hr
  specialize h v w hr
  rw [E.stable]
  by_cases hcase : v = b <;> [rw [if_pos hcase] at h ⊢; rw [if_neg hcase] at h ⊢]
  · exact h.imp (hs v w) (ht v w)
  · exact ⟨hs v w h.1, ht v w h.2⟩


theorem can_con (b : Bool) (hc : ∀ v w, R v w → b = v) : Can B R 1 := by
  refine ⟨.con b, (extra_le_size _ _).trans ?_, hc⟩
  simp [E.size,E.nodes]

theorem can_lit (i : I) (a : Bool)
    (hc : ∀ v w, R v w → w i = some (need a v)) : Can B R 1 := by
  refine ⟨.lit i a, (extra_le_size _ _).trans ?_, hc⟩
  simp [E.size,E.nodes]

theorem reveal_aux {J : Type} (b : Bool) (msg : Word I → J)
    (proofs : ∀ j, Can B (fun v w => R v w ∧ (v = b → msg w = j)) k)
    (U : Finset J) :
    Can B (fun v w => R v w ∧ (v = b → msg w ∈ U)) (U.card*(k+1)+1) := by
  induction U using Finset.induction_on with
  | empty =>
    simp only [card_empty,zero_mul,zero_add]
    apply can_con (!b)
    intro v w h
    apply Eq.symm
    apply bool_opp
    exact fun hv => not_mem_empty _ (h.2 hv)
  | @insert j U hj ih =>
    rw [card_insert_of_not_mem hj]
    refine Can.limit (Can.split b (proofs j) ih ?_) ?_
    · intro v w h
      by_cases he : v = b
      · rw [if_pos he]
        rcases mem_insert.mp (h.2 he) with h' | h'
        · exact Or.inl ⟨h.1,fun _ => h'⟩
        · exact Or.inr ⟨h.1,fun _ => h'⟩
      · rw [if_neg he]
        exact ⟨⟨h.1, fun h => (he h).elim⟩,⟨h.1,fun h => (he h).elim⟩⟩
    · exact le_of_eq (by ring)

theorem reveal {J : Type} [Fintype J] (b : Bool) (msg : Word I → J)
    (proofs : ∀ j, Can B (fun v w => R v w ∧ (v = b → msg w = j)) k) :
    Can B R (Fintype.card J*(k+1)+1) := by
  have h := reveal_aux b msg proofs univ
  rw [card_univ] at h
  exact h.weaken fun v w hv => ⟨hv,fun _ => mem_univ _⟩

theorem flag (b : Bool) (P : Word I → Prop)
    (ha : Can B (fun v w => R v w ∧ (v = b → P w)) k)
    (hb : Can B (fun v w => R v w ∧ (v = b → ¬P w)) l) :
    Can B R (k+l+1) := by
  apply Can.split b ha hb
  intro v w hr
  by_cases hv : v = b
  · rw [if_pos hv]
    exact (Classical.em (P w)).imp (fun h => ⟨hr,fun _ => h⟩) (fun h => ⟨hr,fun _ => h⟩)
  · rw [if_neg hv]
    exact ⟨⟨hr,fun h => (hv h).elim⟩,⟨hr,fun h => (hv h).elim⟩⟩

theorem library {J : Type} [Fintype J] (L : J → Req I)
    (sup : ∀ j, Can ∅ (L j) k)
    (use : ∀ B, (∀ j, Can B (L j) 0) → Can B R l) :
    Can ∅ R (Fintype.card J*k+l) := by
  choose e he ht using sup
  let B := univ.biUnion fun j => (e j).nodes
  have hb : B.card ≤ Fintype.card J*k := by
    rw [← card_univ]
    apply card_biUnion_le_card_mul
    intro j _
    simpa [E.extra] using he j
  have hcan (j : J) : Can B (L j) 0 := by
    refine ⟨e j, ?_, ht j⟩
    have hc : (e j).nodes ⊆ B := fun a ha =>
       mem_biUnion.mpr ⟨j,mem_univ _,ha⟩
    simp [E.extra,sdiff_eq_empty_iff_subset.mpr hc]
  obtain ⟨f,hf,hs⟩ := use B hcan
  refine ⟨f,?_,hs⟩
  simp only [E.extra,sdiff_empty] at hf ⊢
  have sub : f.nodes ⊆ B ∪ (f.nodes \ B) := by
    intro z hz
    by_cases h : z ∈ B
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hz,h⟩)
  exact (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add hb hf))

end
end Hazard


namespace Hazard
open Finset
noncomputable section
open Classical

variable {I : Type} {B : Finset (E I)} {R : Req I} {k : ℕ}

def E.subst (h : I → Bool → E I) : E I → E I
  | .con v => .con v
  | .lit i a => h i a
  | .gate b p q => .gate b (p.subst h) (q.subst h)

def E.pay (h : I → Bool → E I) : E I → Finset (E I)
  | .lit i a => (h i a).nodes
  | e => {e.subst h}

theorem E.subst_cover (e : E I) (h : I → Bool → E I) :
    (e.subst h).nodes ⊆ e.nodes.biUnion (E.pay h) := by
  induction e with
  | con v => simp [E.subst,E.nodes,E.pay]
  | lit i a => simp [E.subst,E.nodes,E.pay]
  | gate b p q hp hq =>
    intro t ht
    rw [E.subst,E.nodes] at ht
    rw [E.nodes,mem_biUnion]
    rcases mem_insert.mp ht with rfl | ht
    · exact ⟨.gate b p q, mem_insert_self _ _, mem_singleton_self _⟩
    rcases mem_union.mp ht with ht | ht
    · obtain ⟨j,hj,h'⟩ := mem_biUnion.mp (hp ht)
      exact ⟨j,mem_insert_of_mem (mem_union_left _ hj),h'⟩
    · obtain ⟨j,hj,h'⟩ := mem_biUnion.mp (hq ht)
      exact ⟨j,mem_insert_of_mem (mem_union_right _ hj),h'⟩

theorem E.subst_cost (e : E I) (h : I → Bool → E I) (hk : 1 ≤ k)
    (he : ∀ i a, (h i a).extra B ≤ k) :
    (e.subst h).extra B ≤ e.size * k := by
  have sub : (e.subst h).nodes \ B ⊆ e.nodes.biUnion (fun j => E.pay h j \ B) := by
    intro x hx
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hx
    obtain ⟨j,hj,he⟩ := mem_biUnion.mp (e.subst_cover h hm)
    exact mem_biUnion.mpr ⟨j,hj,mem_sdiff.mpr ⟨he,hn⟩⟩
  apply (card_le_card sub).trans
  apply card_biUnion_le_card_mul
  intro j _
  apply le_trans (b := (E.pay h j \ B).card) le_rfl
  cases j with
  | lit i a => exact he i a
  | _ => exact (card_le_card sdiff_subset).trans (by simpa [E.pay] using hk)

/-- Only the requested output value v is propagated. The two
private completions need not coincide even on the same word. -/
theorem E.subst_stable (e : E I) (h : I → Bool → E I) (v : Bool)
    (x : I → Bool) (w : Word I)
    (hl : ∀ i a, x i = need a v → (h i a).stable w v) :
    e.eval x = v → (e.subst h).stable w v := by
  induction e with
  | con b => exact id
  | lit i a =>
    intro he
    exact hl i a ((need_iff a _ v).mp he)
  | gate b p q hp hq =>
    intro he
    rw [E.eval,pair_spec] at he
    rw [E.subst,E.stable]
    by_cases hcase : v = b
    · rw [if_pos hcase] at he ⊢
      exact he.imp hp hq
    · rw [if_neg hcase] at he ⊢
      exact ⟨hp he.1,hq he.2⟩

theorem complete_and_run (e : E I) (c : Bool → Word I → I → Bool)
    (hk : 1 ≤ k) (hc : ∀ v w, R v w → e.eval (c v w) = v)
    (hl : ∀ i a, Can B (fun v w => R v w ∧ c v w i = need a v) k) :
    Can B R (e.size*k) := by
  choose h hs ht using hl
  refine ⟨e.subst h,e.subst_cost h hk hs,?_⟩
  intro v w hr
  apply e.subst_stable h v (c v w) w _ (hc v w hr)
  exact fun i a hi => ht i a v w ⟨hr,hi⟩

end
end Hazard


namespace Hazard
open Finset
noncomputable section
open Classical

variable {I : Type} {B : Finset (E I)} {R : Req I}

def raw (w : Word I) (i : I) := (w i).getD false

theorem raw_some {w : Word I} {i : I} (h : w i ≠ none) : w i = some (raw w i) := by
  unfold raw
  cases hw : w i
  · exact (h hw).elim
  · rfl

local instance : Std.Commutative Bool.xor := ⟨Bool.xor_comm⟩

def parity (S : Finset I) (x : I → Bool) := S.fold Bool.xor false x

theorem parity_insert {i : I} {S : Finset I} (x : I → Bool) (hi : i ∉ S) :
    parity (insert i S) x = (x i ^^ parity S x) := fold_insert hi

theorem parity_del {i : I} {S : Finset I} (x : I → Bool) (hi : i ∈ S) :
    parity S x = (x i ^^ parity (S.erase i) x) := by
  have h := parity_insert x (not_mem_erase i S)
  rwa [insert_erase hi] at h

def BudgetPair (h : Bool → E I) := (h true).nodes ∪ (h false).nodes

theorem pair_wire_cost (h : Bool → E I) (B : Finset (E I)) :
    (BudgetPair h).card ≤ B.card + ((h true).extra B + (h false).extra B) := by
  have sub : BudgetPair h ⊆ B ∪ ((h true).nodes \ B ∪ (h false).nodes \ B) := by
    intro z hz
    by_cases h : z ∈ B
    · exact mem_union_left _ h
    · apply mem_union_right
      exact mem_union.mpr ((mem_union.mp hz).imp
        (fun h' => mem_sdiff.mpr ⟨h',h⟩) (fun h' => mem_sdiff.mpr ⟨h',h⟩))
  exact (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))

def xor_step (i : I) (h : Bool → E I) (a : Bool) : E I :=
  .gate true (.gate false (.lit i true) (h (!a))) (.gate false (.lit i false) (h a))

theorem xor_step_cost (i : I) (h : Bool → E I) (a : Bool) :
    (xor_step i h a).extra (BudgetPair h) ≤ 5 := by
  let B := BudgetPair h
  have h0 (a : Bool) : (h a).extra B = 0 := by
    have sub : (h a).nodes ⊆ B := by
      cases a
      · exact subset_union_right
      · exact subset_union_left
    simp [E.extra,sdiff_eq_empty_iff_subset.mpr sub]
  have h1 (a : Bool) : (E.lit i a).extra B ≤ 1 :=
    (extra_le_size _ _).trans (by simp [E.size,E.nodes])
  have h2 (a c : Bool) : (E.gate false (.lit i a) (h c)).extra B ≤ 2 := by
    apply (gate_cost _ _ _ _).trans
    rw [h0 c]
    exact Nat.add_le_add_right (h1 a) 1
  exact (gate_cost _ _ _ _).trans (Nat.add_le_add_right (Nat.add_le_add
    (h2 true (!a)) (h2 false a)) 1)

theorem xor_step_correct (i : I) (h : Bool → E I) (a s t : Bool) (w : Word I)
    (hi : w i = some s)
    (hc : ∀ b, (h b).stable w (need b t)) :
    (xor_step i h a).stable w (need a (s ^^ t)) := by
  have hp := hc true
  have hn := hc false
  cases a <;> cases s <;> cases t <;>
    simp [xor_step,E.stable,need,hi] at hp hn ⊢ <;> simp [hp,hn]

theorem parity_pair (S : Finset I) :
    ∃ h : Bool → E I, (BudgetPair h).card ≤ 10*S.card+2 ∧
      ∀ w : Word I, (∀ i ∈ S, w i ≠ none) →
        ∀ a, (h a).stable w (need a (parity S (raw w))) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun a => .con (need a false), ?_, ?_⟩
    · apply (card_union_le _ _).trans
      simp [E.nodes]
    · simp [parity,E.stable]
  | @insert i S hi ih =>
    obtain ⟨h,hsize,hc⟩ := ih
    refine ⟨xor_step i h, ?_, ?_⟩
    · apply (pair_wire_cost _ (BudgetPair h)).trans
      rw [card_insert_of_not_mem hi]
      have h' := xor_step_cost i h true
      have h'' := xor_step_cost i h false
      omega
    · intro w hw a
      rw [parity_insert _ hi]
      apply xor_step_correct
      · exact raw_some (hw i (mem_insert_self _ _))
      · exact hc w (fun j hj => hw j (mem_insert_of_mem hj))

theorem can_parity [Fintype I] (S : Finset I) (a : Bool)
    (hc : ∀ v w, R v w → (∀ i ∈ S, w i ≠ none) ∧ parity S (raw w) = need a v) :
    Can B R (10*Fintype.card I+2) := by
  obtain ⟨h,hsize,he⟩ := parity_pair S
  refine ⟨h a,(extra_le_size _ _).trans ?_, ?_⟩
  · have sub : (h a).nodes ⊆ BudgetPair h := by
      cases a
      · exact subset_union_right
      · exact subset_union_left
    have hs := card_le_univ S
    exact (card_le_card sub).trans (hsize.trans (by omega))
  · intro v w hr
    obtain ⟨hw,hp⟩ := hc v w hr
    simpa [hp] using he w hw a

end
end Hazard


namespace Hazard
open Finset
noncomputable section
open Classical

variable {I J : Type}

/-- Isolate a public position i from all the other stars of one
private word. It is not necessary that i itself be a star. -/
def Selector (F : J → Finset I) (d : ℕ) : Prop :=
  ∀ i (X : Finset I), X.card ≤ d → ∃ j, i ∈ F j ∧ ∀ x ∈ X, x ∈ F j → x = i

def len (n : ℕ) := Nat.log 2 (n+1) + 1
abbrev Info (n d : ℕ) := Fin d → Option (Fin (len n) × Bool)

theorem info_card (n d : ℕ) :
    Fintype.card (Info n d) = (2 * len n + 1)^d := by
  simp [Info,Fintype.card_fun,Nat.mul_comm]

theorem selectors [Fintype I] (d : ℕ) :
    ∃ F : Info (Fintype.card I) d → Finset I, Selector F d := by
  let n := Fintype.card I
  have hn : n ≤ Fintype.card (Fin (len n) → Bool) := by
    simpa [Fintype.card_fun,len] using
      (show n ≤ 2 ^ (Nat.log 2 (n+1) + 1) by
        have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n+1)
        omega)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hn
  let place := Option (Fin (len n) × Bool)
  let hit (x : I) (p : place) := ∀ j b, p = some (j,b) → f x j = b
  let F (z : Info n d) := univ.filter (fun x => ∀ r, hit x (z r))
  refine ⟨F,?_⟩
  intro i X hX
  have hx : Fintype.card (↥X) ≤ Fintype.card (Fin d) := by simpa using hX
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hx
  let valid := {p : place // hit i p}
  let nil : valid := ⟨none,by simp [hit]⟩
  have sep (x : ↥X) : ∃ t : valid, hit x t.val → (x : I) = i := by
    by_cases h : (x : I) = i
    · exact ⟨nil,fun _ => h⟩
    have hne : ¬ ∀ p, f x p = f i p :=
      fun he => h (f.injective (funext he))
    obtain ⟨p,hp⟩ := not_forall.mp hne
    refine ⟨⟨some (p,f i p),?_⟩,fun ht => (hp (ht p _ rfl)).elim⟩
    intro j b he
    cases he
    rfl
  choose t ht using sep
  let u := Function.extend g t (fun _ => nil)
  refine ⟨fun j => (u j).val,mem_filter.mpr ⟨mem_univ _,fun j => (u j).property⟩,?_⟩
  intro x hm h
  let y : ↥X := ⟨x,hm⟩
  have h' : hit x (u (g y)).val := (mem_filter.mp h).2 (g y)
  rw [show u (g y) = t y from g.injective.extend_apply t _ y] at h'
  exact ht y h'

/-- Pay a parameter-only factor for every fixed power of the logarithm. -/
theorem len_power (n q : ℕ) :
    len n ^ q ≤ (q.factorial * 2^(1+q)) * (n+1) := by
  let L := len n
  have h (r : ℕ) : L ^ r ≤ (L+1).ascFactorial r := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.ascFactorial_succ,pow_succ']
      exact Nat.mul_le_mul (by omega) ih
  apply (h q).trans
  rw [Nat.ascFactorial_eq_factorial_mul_choose]
  have hpos : 0 < L + q := by unfold L len; omega
  calc
    _ ≤ q.factorial * 2^(L+q) :=
      Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _ hpos).le
    _ = (q.factorial * 2^(1+q)) * 2^(Nat.log 2 (n+1)) := by
      rw [show L+q = (1+q)+Nat.log 2 (n+1) by unfold L len; omega,pow_add]
      ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))

end
end Hazard


namespace Hazard
open Finset
noncomputable section
open Classical

variable {I J : Type} [Fintype I]

abbrev Masks (I : Type) := Finset (Bool × Finset I)
abbrev Left := Bool → ℕ
abbrev Msg (M : Masks I) := Bool → ↥M → Bool

def stars (w : Word I) : Finset I := univ.filter (fun i => w i = none)

def outside (M : Masks I) (w : Word I) : Finset I :=
  (stars w).filter fun i => ¬∃ m ∈ M, i ∈ m.2

def legal (M : Masks I) (v : Bool) (w : Word I) : Prop :=
  ∀ m ∈ M, ∀ i ∈ m.2, w i = none →
    m.1 = v ∧ ∀ j ∈ m.2, j ≠ i → w j ≠ none

def Root (e : E I) (d : ℕ) : Req I := fun v w =>
  (stars w).card ≤ d ∧ ∀ x, Ext w x → e.eval x = v

def State (e : E I) (d : ℕ) (M : Masks I) (u : Left) : Req I := fun v w =>
  Root e d v w ∧ legal M v w ∧ (outside M w).card ≤ u v

def report (M : Masks I) (w : Word I) (m : ↥M) := parity m.val.2 (raw w)

def Live (e : E I) (d : ℕ) (M : Masks I) (u : Left) (p : Msg M) : Req I :=
  fun v w => State e d M u v w ∧ report M w = p v

def group (M : Masks I) (i : I) : Option (↥M) :=
  if h : ∃ m : ↥M, i ∈ m.val.2 then some h.choose else none

omit [Fintype I] in
theorem group_some {M : Masks I} {i : I} {m : ↥M} (h : group M i = some m) :
    i ∈ m.val.2 := by
  unfold group at h
  split at h
  next h' =>
    cases h
    exact h'.choose_spec
  next => contradiction

omit [Fintype I] in
theorem group_none {M : Masks I} {i : I} (h : group M i = none) :
    ¬∃ m ∈ M, i ∈ m.2 := by
  rintro ⟨m,hm,hi⟩
  have hex : ∃ m : ↥M, i ∈ m.val.2 := ⟨⟨m,hm⟩,hi⟩
  simp [group,hex] at h

def fill {M : Masks I} (p : Msg M) (v : Bool) (w : Word I) (i : I) :=
  if w i = none then
    match group M i with
    | none => false
    | some m => (p (!v) m ^^ parity (m.val.2.erase i) (raw w))
  else raw w i

omit [Fintype I] in
theorem fill_ext {M : Masks I} (p : Msg M) (v : Bool) (w : Word I) :
    Ext w (fill p v w) := by
  intro i b he
  simp [fill,raw,he]

omit [Fintype I] in
theorem fill_known {M : Masks I} (p : Msg M) (v : Bool) (w : Word I) (i : I)
    (h : w i ≠ none) : w i = some (fill p v w i) := by
  rw [fill,if_neg h]
  exact raw_some h

theorem stars_mem {i : I} {w : Word I} : i ∈ stars w ↔ w i = none := by simp [stars]

def after (u : Left) (s v : Bool) := if v = s then u v - 1 else u v

def update (M : Masks I) (s : Bool) (F : J → Finset I) (a b : J) : Masks I :=
  insert (s, F a ∩ F b) M

theorem promote {M : Masks I} {i : I} {v s : Bool} {w : Word I} {u : Left}
    {d : ℕ} {e : E I} {F : J → Finset I} {a b : J}
    (hn : group M i = none) (h : State e d M u v w)
    (hw : w i = none ↔ v = s) (ha : i ∈ F a) (hb : i ∈ F b)
    (hx : ∀ j ∈ stars w, j ∈ F a ∩ F b → j = i) :
    State e d (update M s F a b) (after u s) v w := by
  let m := (s, F a ∩ F b)
  refine ⟨h.1,?_,?_⟩
  · intro l hl j hj he
    rcases mem_insert.mp hl with h' | h'
    · subst l
      have hji := hx _ (stars_mem.mpr he) hj
      subst j
      exact ⟨(hw.mp he).symm,fun x hm hne h' => hne (hx x (stars_mem.mpr h') hm)⟩
    · exact h.2.1 l h' j hj he
  · have sub : outside (update M s F a b) w ⊆ outside M w := by
      intro j hj
      obtain ⟨hm,hc⟩ := mem_filter.mp hj
      refine mem_filter.mpr ⟨hm,?_⟩
      rintro ⟨l,hl,h'⟩
      exact hc ⟨l,mem_insert_of_mem hl,h'⟩
    unfold after
    by_cases he : v = s
    · rw [if_pos he]
      have hlt : outside (update M s F a b) w ⊂ outside M w := by
        apply (ssubset_iff_of_subset sub).mpr
        refine ⟨i,mem_filter.mpr ⟨stars_mem.mpr (hw.mpr he),group_none hn⟩, ?_⟩
        intro hi
        exact (mem_filter.mp hi).2 ⟨m,mem_insert_self _ _,mem_inter.mpr ⟨ha,hb⟩⟩
      have h1 := (card_lt_card hlt).trans_le h.2.2
      omega
    · rw [if_neg he]
      exact (card_le_card sub).trans h.2.2

theorem out_room {M : Masks I} {i : I} {v : Bool} {w : Word I} {u : Left}
    {d : ℕ} {e : E I} (hn : group M i = none) (h : State e d M u v w)
    (hw : w i = none) : 0 < u v := by
  apply lt_of_lt_of_le _ h.2.2
  exact card_pos.mpr ⟨i,mem_filter.mpr ⟨stars_mem.mpr hw,group_none hn⟩⟩

end
end Hazard


namespace Hazard
open Finset
noncomputable section
open Classical

variable {I J : Type} {B : Finset (E I)} {R : Req I} {k d : ℕ}

def exchange (r k : ℕ) := r*(r*(k+1)+1+1)+1

theorem reveal_two [Fintype J] (msg : Word I → J)
    (hp : ∀ a b, Can B (fun v w => R v w ∧ msg w = (if v then a else b)) k) :
    Can B R (exchange (Fintype.card J) k) := by
  apply reveal true msg
  intro a
  apply reveal false msg
  intro b
  apply (hp a b).weaken
  intro v w h
  refine ⟨h.1.1, ?_⟩
  cases v
  · exact h.2 rfl
  · exact h.1.2 rfl

theorem exch_le {a b k l : ℕ} (h : a ≤ b) (h' : k ≤ l) :
    exchange a k ≤ exchange b l := by
  unfold exchange
  gcongr

def twist (c a : Bool) := if c then !a else a

theorem xorel (c a v t : Bool) (h : (c ^^ t) = need a v) :
    t = need (twist c a) v := by
  cases c <;> cases a <;> cases v <;> cases t <;> first | rfl | contradiction

theorem xorel' (c a v t : Bool) (h : (need a v ^^ t) = c) :
    t = need (twist c a) v := by
  cases c <;> cases a <;> cases v <;> cases t <;> first | rfl | contradiction

theorem zero_side (a v : Bool) (h : false = need a v) : v = !a := by
  cases a <;> cases v <;> first | rfl | contradiction

variable [Fintype I] {M : Masks I} {e : E I} {u : Left} {p : Msg M} {i : I} {a : Bool}

def LitTask (e : E I) (d : ℕ) (M : Masks I) (u : Left) (p : Msg M)
    (i : I) (a : Bool) : Req I :=
  fun v w => Live e d M u p v w ∧ fill p v w i = need a v

theorem stop_case (s : Bool)
    (ho : ∀ v w, LitTask e d M u p i a v w → w i = none → v = s) :
    Can B (fun v w => LitTask e d M u p i a v w ∧ (v = s → w i ≠ none)) 1 := by
  apply can_lit i a
  intro v w h
  have hf : w i ≠ none := fun hn => h.2 (ho v w h.1 hn) hn
  exact (fill_known p v w i hf).trans (congrArg some h.1.2)

theorem covered (m : ↥M) (hg : group M i = some m) :
    Can B (LitTask e d M u p i a) (10*Fintype.card I+2+1+1) := by
  let s := m.val.1
  have hi := group_some hg
  have own (v w) (h : LitTask e d M u p i a v w) (he : w i = none) : v = s :=
    (h.1.1.2.1 m.val m.property i hi he).1.symm
  refine flag (k := 10*Fintype.card I+2) (l := 1) s (fun w => w i = none) ?_ (stop_case s own)
  apply can_parity (m.val.2.erase i) (twist (p (!s) m) a)
  intro v w h
  have leg := h.1.1.1.2.1 m.val m.property
  have hf := h.1.2
  by_cases hv : v = s
  · have he := h.2 hv
    have hu := (leg i hi he).2
    refine ⟨fun j hj => hu j (mem_of_mem_erase hj) (ne_of_mem_erase hj), ?_⟩
    rw [fill,if_pos he,hg,hv] at hf
    rw [hv]
    exact xorel _ _ _ _ hf
  · have all (j) (hj : j ∈ m.val.2) : w j ≠ none :=
      fun he => hv (leg j hj he).1.symm
    refine ⟨fun j hj => all j (mem_of_mem_erase hj), ?_⟩
    have hr : parity m.val.2 (raw w) = p v m := congrFun h.1.1.2 m
    rw [fill,if_neg (all i hi)] at hf
    rw [parity_del _ hi,hf] at hr
    rw [← bool_opp hv]
    exact xorel' _ _ _ _ hr

def next (e : E I) (d : ℕ) (M : Masks I) (u : Left) (F : J → Finset I)
    (j : Bool × J × J) : Req I :=
  if 0 < u j.1 then State e d (update M j.1 F j.2.1 j.2.2) (after u j.1)
  else fun v _ => (!j.1) = v

variable [Fintype J] {F : J → Finset I}

theorem promote_case (hd : Selector F d)
    (sup : ∀ j, Can B (next e d M u F j) 0)
    (hn : group M i = none) :
    Can B (LitTask e d M u p i a) (exchange (Fintype.card J) 0+1+1) := by
  let s := !a
  have own (v w) (h : LitTask e d M u p i a v w) (he : w i = none) : v = s := by
    have hf := h.2
    rw [fill,if_pos he,hn] at hf
    exact zero_side a v hf
  refine flag s (fun w => w i = none) ?_ (stop_case s own)
  let A := {j : J // i ∈ F j}
  have sel (w : Word I) : ∃ t : A, (stars w).card ≤ d →
      ∀ x ∈ stars w, x ∈ F t.val → x = i := by
    by_cases hw : (stars w).card ≤ d
    · obtain ⟨j,hj,h'⟩ := hd i _ hw
      exact ⟨⟨j,hj⟩,fun _ => h'⟩
    · obtain ⟨j,hj,_⟩ := hd i ∅ (by simp)
      exact ⟨⟨j,hj⟩,fun h => (hw h).elim⟩
  choose t ht using sel
  have hcard : Fintype.card A ≤ Fintype.card J := Fintype.card_subtype_le _
  apply Can.limit _ (exch_le hcard (le_refl 0))
  apply reveal_two t
  intro b c
  by_cases hpos : 0 < u s
  · apply (sup (s,b.val,c.val)).weaken
    intro v w h
    rw [next,if_pos hpos]
    have state := h.1.1.1.1
    have hwi : w i = none ↔ v = s := ⟨own v w h.1.1,h.1.2⟩
    apply promote hn state hwi b.property c.property
    intro j hj hm
    apply ht w state.1.1 j hj
    rw [h.2]
    cases v
    · exact (mem_inter.mp hm).2
    · exact (mem_inter.mp hm).1
  · have hempty := sup (s,b.val,c.val)
    rw [next,if_neg hpos] at hempty
    -- A constant already costs one. The library stores one for
    -- the empty-owner branch, retaining all opposite-side inputs.
    apply hempty.weaken
    intro v w h
    by_cases hv : v = s
    · have hroom := out_room hn h.1.1.1.1 (h.1.2 hv)
      rw [hv] at hroom
      exact (hpos hroom).elim
    · exact (bool_opp hv).symm

end
end Hazard


namespace Hazard
open Finset
noncomputable section
open Classical

variable {I J : Type} [Fintype I] [Fintype J] {B : Finset (E I)}
  {e : E I} {M : Masks I} {u : Left} {d : ℕ} {F : J → Finset I}

def width (r n : ℕ) := 10*n + 2 + exchange r 0 + 1 + 1
def inside (d r n s : ℕ) := exchange (2^(2*d)) (s * width r n)
def fan (r : ℕ) := 2*(r*r)
def budget (d r n s t : ℕ) := (fan r + 1)^(t+1) * (inside d r n s + 1)

/-- The current private completions share all next-state gates,
including across different parity reports and different i. -/
theorem one_visit (hd : Selector F d) (hc : M.card ≤ 2*d)
    (sup : ∀ j, Can B (next e d M u F j) 0) :
    Can B (State e d M u) (inside d (Fintype.card J) (Fintype.card I) e.size) := by
  have hm : Fintype.card (↥M → Bool) ≤ 2 ^ (2*d) := by
    rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_bool]
    exact Nat.pow_le_pow_right (by decide) hc
  apply Can.limit _ (exch_le hm (le_refl _))
  apply reveal_two (report M)
  intro x y
  let p : Msg M := fun v => if v then x else y
  change Can B (Live e d M u p) _
  apply complete_and_run e (fill p)
  · unfold width
    omega
  · intro v w h
    exact h.1.1.2 _ (fill_ext p v w)
  · intro i a
    cases hm : group M i with
    | none =>
      apply (promote_case (p := p) (a := a) hd sup hm).limit
      unfold width
      omega
    | some m =>
      apply (covered (e := e) (u := u) (d := d) (p := p) (a := a) m hm).limit
      unfold width
      omega

theorem budget_step (d r n s t : ℕ) :
    fan r * budget d r n s t + inside d r n s ≤ budget d r n s (t+1) := by
  unfold budget
  have h : inside d r n s ≤ (fan r + 1) ^ (t+1) * (inside d r n s + 1) := by
    apply le_trans (Nat.le_succ _)
    exact Nat.le_mul_of_pos_left _ (pow_pos (Nat.succ_pos _) _)
  rw [pow_succ' _ (t+1),mul_assoc,add_mul,one_mul]
  exact Nat.add_le_add_left h _

theorem budget_base (d r n s : ℕ) :
    fan r * 1 + inside d r n s ≤ budget d r n s 0 := by
  unfold budget
  simp only [zero_add,pow_one]
  nlinarith [Nat.zero_le (fan r * inside d r n s)]

theorem budget_pos (d r n s t : ℕ) : 1 ≤ budget d r n s t :=
  Nat.mul_pos (pow_pos (Nat.succ_pos _) _) (Nat.succ_pos _)

theorem dec (s : Bool) (u : Left) (h : 0 < u s) :
    after u s true + after u s false + 1 = u true + u false := by
  cases s <;> simp [after] <;> omega

theorem induct_cost (hd : Selector F d) (t : ℕ)
    (ht : u true + u false = t) (hm : M.card + t ≤ 2*d) :
    Can ∅ (State e d M u) (budget d (Fintype.card J) (Fintype.card I) e.size t) := by
  have hcard : Fintype.card (Bool × J × J) = fan (Fintype.card J) := by
    simp [Fintype.card_prod,fan]
  induction t generalizing M u with
  | zero =>
    have sup (j : Bool × J × J) : Can ∅ (next e d M u F j) 1 := by
      have h : ¬ 0 < u j.1 := by cases j.1 <;> omega
      rw [next,if_neg h]
      exact can_con (!j.1) (fun _ _ h' => h')
    apply (library (next e d M u F) sup
      (fun _ h => one_visit hd (by omega) h)).limit
    rw [hcard]
    exact budget_base _ _ _ _
  | succ t ih =>
    have sup (j : Bool × J × J) :
        Can ∅ (next e d M u F j) (budget d (Fintype.card J) (Fintype.card I) e.size t) := by
      by_cases h : 0 < u j.1
      · rw [next,if_pos h]
        apply ih
        · have he := dec j.1 u h
          omega
        · have hs : (update M j.1 F j.2.1 j.2.2).card ≤ M.card + 1 :=
            card_insert_le _ _
          omega
      · rw [next,if_neg h]
        apply Can.limit _ (budget_pos _ _ _ _ _)
        exact can_con (!j.1) (fun _ _ h' => h')
    apply (library (next e d M u F) sup
      (fun _ h => one_visit hd (by omega) h)).limit
    rw [hcard]
    exact budget_step _ _ _ _ _

theorem root_cost (hd : Selector F d) (e : E I) :
    Can ∅ (Root e d)
      (budget d (Fintype.card J) (Fintype.card I) e.size (2*d)) := by
  apply (induct_cost (u := fun _ => d) (M := ∅) (e := e)
    hd (2*d) (by simp [two_mul]) (by simp)).weaken
  intro v w h
  refine ⟨h,by simp [legal],?_⟩
  exact (card_le_card (filter_subset _ _)).trans h.1

end
end Hazard


namespace Hazard
open Finset
noncomputable section
open Classical

theorem exch_bound (r k : ℕ) :
    exchange r k + 1 ≤ (r+2)^2*(k+1) := by
  have h (x : ℕ) (p : 0 < x) : r*x + 1 + 1 ≤ (r+2)*x := by
    rw [add_mul]
    omega
  calc
    _ ≤ (r+2)*(r*(k+1)+1+1) := h _ (by omega)
    _ ≤ (r+2)*((r+2)*(k+1)) := Nat.mul_le_mul_left _ (h _ (by omega))
    _ = _ := by ring

theorem width_bound {r : ℕ} (hr : 0 < r) (n : ℕ) :
    width r n + 1 ≤ 19*(n+1)*r^2 := by
  have hr' : r ≤ r^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ hr
  have h := Nat.le_mul_of_pos_right (19*(n+1)) (lt_of_lt_of_le hr hr')
  have hn := Nat.le_mul_of_pos_right n (lt_of_lt_of_le hr hr')
  unfold width exchange
  simp only [zero_add,mul_one]
  nlinarith

theorem budget_bound (d r n s : ℕ) (hr : 0 < r) :
    budget d r n s (2*d) ≤
      (3^(2*d+1) * (2^(2*d)+2)^2 * 19) * (s+1) * (n+1) * r^(4*d+4) := by
  have hf : fan r + 1 ≤ 3*r^2 := by
    have h : 0 < r^2 := pow_pos hr _
    unfold fan
    rw [pow_two] at *
    omega
  have hw : s * width r n + 1 ≤ (s+1)*(19*(n+1)*r^2) := by
    apply le_trans _ (Nat.mul_le_mul_left (s+1) (width_bound hr n))
    rw [add_mul,mul_add]
    omega
  have hi : inside d r n s + 1 ≤ (2^(2*d)+2)^2*((s+1)*(19*(n+1)*r^2)) :=
    (exch_bound _ _).trans (Nat.mul_le_mul_left _ hw)
  unfold budget
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left hf (2*d+1)) hi).trans
  apply le_of_eq
  rw [mul_pow,← pow_mul,show 4*d+4 = 2*(2*d+1)+2 by ring,pow_add r]
  ring

def qexp (d : ℕ) := d*(4*d+4)

def factor (d : ℕ) :=
  (3^(2*d+1) * (2^(2*d)+2)^2 * 19) *
  3^(qexp d) * ((qexp d).factorial * 2^(1+qexp d))

theorem info_bound (d n : ℕ) :
    ((2 * len n + 1)^d)^(4*d+4) ≤
      3^(qexp d) * (((qexp d).factorial * 2^(1+qexp d)) * (n+1)) := by
  have hl : 1 ≤ len n := Nat.succ_pos _
  rw [← pow_mul]
  apply le_trans (Nat.pow_le_pow_left (show 2*len n+1 ≤ 3*len n by omega) _)
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ (len_power _ _)

theorem final_bound (d n s : ℕ) :
    budget d (Fintype.card (Info n d)) n s (2*d) ≤
    factor d * (s+1)*(n+1)^2 := by
  rw [info_card]
  apply (budget_bound d _ n s (pow_pos (Nat.succ_pos _) _)).trans
  apply (Nat.mul_le_mul_left _ (info_bound d n)).trans
  unfold factor
  exact le_of_eq (by ring)

variable {I : Type} [Fintype I]

/-- Fixed-parameter size bound for the negation-normal-form input. -/
theorem compile_nnf (d : ℕ) (e : E I) :
    ∃ h : E I, h.size ≤ factor d * (e.size+1)*(Fintype.card I+1)^2 ∧
      ∀ v w, Root e d v w → h.stable w v := by
  obtain ⟨F,hd⟩ := selectors (I := I) d
  have hc := (root_cost hd e).limit (final_bound _ _ _)
  simpa [Can,E.extra,E.size] using hc

end
end Hazard


namespace Hazard
open Finset
noncomputable section
open Classical

variable {I : Type}

/-- Ordinary Boolean circuit, counted with sharing as in E. -/
inductive Circuit (I : Type) where
  | con (v : Bool)
  | inp (i : I)
  | neg (p : Circuit I)
  | gate (b : Bool) (p q : Circuit I)

def Circuit.nodes : Circuit I → Finset (Circuit I)
  | .con v => {.con v}
  | .inp i => {.inp i}
  | .neg p => insert (.neg p) p.nodes
  | .gate b p q => insert (.gate b p q) (p.nodes ∪ q.nodes)

def Circuit.size (e : Circuit I) := e.nodes.card

def Circuit.eval : Circuit I → (I → Bool) → Bool
  | .con v, _ => v
  | .inp i, x => x i
  | .neg p, x => !(p.eval x)
  | .gate b p q, x => pair b (p.eval x) (q.eval x)

def Circuit.nnf : Circuit I → Bool → E I
  | .con v, a => .con (need a v)
  | .inp i, a => .lit i a
  | .neg p, a => p.nnf (!a)
  | .gate b p q, a => .gate (need a b) (p.nnf a) (q.nnf a)

theorem deMorgan (a b x y : Bool) :
    pair (need a b) (need a x) (need a y) = need a (pair b x y) := by
  cases a <;> cases b <;> cases x <;> cases y <;> rfl

theorem Circuit.nnf_correct (e : Circuit I) (x : I → Bool) (a : Bool) :
    (e.nnf a).eval x = need a (e.eval x) := by
  induction e generalizing a with
  | con v => rfl
  | inp i => rfl
  | neg p ih => rw [nnf,eval,ih,need_neg,need_flip]
  | gate b p q ih jh => rw [nnf,eval,E.eval,ih,jh,deMorgan]

theorem Circuit.nnf_cover (e : Circuit I) (a : Bool) (t : E I) :
    t ∈ (e.nnf a).nodes → ∃ g ∈ e.nodes, ∃ b, g.nnf b = t := by
  induction e generalizing a with
  | con v =>
    intro h
    exact ⟨.con v,mem_singleton_self _,a,(mem_singleton.mp h).symm⟩
  | inp i =>
    intro h
    exact ⟨.inp i,mem_singleton_self _,a,(mem_singleton.mp h).symm⟩
  | neg p ih =>
    intro h
    obtain ⟨g,hg,h'⟩ := ih (!a) h
    exact ⟨g,mem_insert_of_mem hg,h'⟩
  | gate b p q hp hq =>
    intro h
    rw [nnf,E.nodes] at h
    rcases mem_insert.mp h with rfl | h
    · exact ⟨.gate b p q,mem_insert_self _ _,a,rfl⟩
    rcases mem_union.mp h with h | h
    · obtain ⟨g,hg,h'⟩ := hp a h
      exact ⟨g,mem_insert_of_mem (mem_union_left _ hg),h'⟩
    · obtain ⟨g,hg,h'⟩ := hq a h
      exact ⟨g,mem_insert_of_mem (mem_union_right _ hg),h'⟩

theorem Circuit.nnf_size (e : Circuit I) (a : Bool) :
    (e.nnf a).size ≤ 2*e.size := by
  let f (z : Circuit I × Bool) := z.1.nnf z.2
  have sub : (e.nnf a).nodes ⊆ (e.nodes ×ˢ univ).image f := by
    intro t ht
    obtain ⟨g,hg,b,hb⟩ := e.nnf_cover a t ht
    exact mem_image.mpr ⟨(g,b),mem_product.mpr ⟨hg,mem_univ _⟩,hb⟩
  apply (card_le_card sub).trans
  apply card_image_le.trans
  simp [size,Nat.mul_comm]

variable [Fintype I]

def Correct (d : ℕ) (e : Circuit I) (h : E I) : Prop :=
  (∀ x, h.eval x = e.eval x) ∧
  (∀ w : Word I, (stars w).card ≤ d → ∀ v,
    h.stable w v ↔ ∀ x, Ext w x → e.eval x = v)

/-- All n, including zero, all d, including d larger than n.
The numerical overhead depends only on d. -/
theorem compile (d : ℕ) (e : Circuit I) :
    ∃ h : E I, h.size ≤ factor d * (2*e.size+1)*(Fintype.card I+1)^2 ∧
      Correct d e h := by
  obtain ⟨h,hs,hc⟩ := compile_nnf d (e.nnf true)
  have size := e.nnf_size true
  have force (w : Word I) (v : Bool) (hw : (stars w).card ≤ d)
      (he : ∀ x, Ext w x → e.eval x = v) : h.stable w v := by
    apply hc v w
    refine ⟨hw,fun x hx => ?_⟩
    rw [Circuit.nnf_correct,he x hx]
    rfl
  have corr (x : I → Bool) : h.eval x = e.eval x := by
    let w : Word I := fun i => some (x i)
    have hw : (stars w).card ≤ d := by simp [stars,w]
    have ext : Ext w x := fun i _ h => Option.some.inj h
    apply stable_sound _ w x _ ext
    apply force w _ hw
    intro y hy
    rw [show y = x from funext (fun i => hy i _ rfl)]
  refine ⟨h,hs.trans ?_,corr,?_⟩
  · gcongr
  · intro w hw v
    refine ⟨fun h' x hx => ?_,force w v hw⟩
    rw [← corr x]
    exact stable_sound h w x v hx h'

theorem fixed_parameter :
    ∃ C : ℕ → ℕ, ∀ (I : Type) [Fintype I] (d : ℕ) (e : Circuit I),
      ∃ h : E I, h.size ≤ C d * (e.size+1)*(Fintype.card I+1)^2 ∧
        Correct d e h := by
  refine ⟨fun d => factor d * 2,?_⟩
  intro I _ d e
  obtain ⟨h,hs,hc⟩ := compile d e
  refine ⟨h,hs.trans ?_,hc⟩
  rw [mul_assoc (factor d) 2]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))

#print axioms Hazard.compile
#print axioms Hazard.fixed_parameter

end
end Hazard
