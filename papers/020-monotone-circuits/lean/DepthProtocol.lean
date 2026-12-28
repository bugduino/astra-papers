import Width
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.BigOperators

/-! Communication and decision tree models. Both players reach a
common answer at a leaf. Communication cost counts individual bits. -/
noncomputable section
namespace Comparison.Depth
open Finset
open scoped Classical

inductive Query (I B A : Type) where
  | answer (a : A)
  | ask (i : I) (next : B → Query I B A)

inductive Speaker (X Y C : Type) where
  | alice (f : X → C)
  | bob (g : Y → C)

inductive Protocol (X Y A : Type) where
  | answer (a : A)
  | send (bit : Speaker X Y Bool) (next : Bool → Protocol X Y A)

variable {I B A X Y C M : Type}

def Speaker.read (s : Speaker X Y C) (x : X) (y : Y) : C :=
  match s with
  | .alice f => f x
  | .bob g => g y

def Speaker.map (s : Speaker X Y C) (f : C → B) : Speaker X Y B :=
  match s with
  | .alice g => .alice (f ∘ g)
  | .bob g => .bob (f ∘ g)

@[simp] theorem Speaker.map_read (s : Speaker X Y C) (f : C → B) (x : X) (y : Y) :
    (s.map f).read x y = f (s.read x y) := by cases s <;> rfl

def Protocol.run (P : Protocol X Y A) (x : X) (y : Y) : A :=
  match P with
  | .answer a => a
  | .send s next => (next (s.read x y)).run x y

def Protocol.cost : Protocol X Y A → ℕ
  | .answer _ => 0
  | .send _ next => univ.sup (fun c => (next c).cost) + 1

def Query.run (D : Query I B A) (z : I → B) : A :=
  match D with
  | .answer a => a
  | .ask i next => (next (z i)).run z

def Query.cost [Fintype B] : Query I B A → ℕ
  | .answer _ => 0
  | .ask _ next => univ.sup (fun b => (next b).cost) + 1

def bits (C : Type) [Fintype C] := Nat.clog 2 (Fintype.card C)

private theorem send_bits (t : ℕ) (s : Speaker X Y (Fin t → Bool))
    (next : (Fin t → Bool) → Protocol X Y A) (n : ℕ) (hn : ∀ b, (next b).cost ≤ n) :
    ∃ P : Protocol X Y A, P.cost ≤ t+n ∧
      ∀ x y, P.run x y = (next (s.read x y)).run x y := by
  induction t with
  | zero =>
    let w : Fin 0 → Bool := Fin.elim0
    exact ⟨next w,by simpa using hn w,fun x y => by rw [Subsingleton.elim (s.read x y) w]⟩
  | succ t ih =>
    let b := s.map (fun v => v 0)
    let rest := s.map (fun v (j : Fin t) => v j.succ)
    choose P hP using fun i : Bool => ih rest
      (fun v => next (Fin.cases i v)) (fun v => hn _)
    refine ⟨.send b P,?_,?_⟩
    · rw [Protocol.cost,Nat.succ_add]
      exact Nat.succ_le_succ (Finset.sup_le fun v _ => (hP v).1)
    · intro x y
      rw [Protocol.run,(hP _).2]
      have h : (Fin.cases (b.read x y) (rest.read x y) : Fin (t+1) → Bool) = s.read x y := by
        funext j
        induction j using Fin.cases with
        | zero => simp [b]
        | succ j => simp [rest]
      rw [h]

theorem send_symbol [Fintype C] [Nonempty C] (s : Speaker X Y C)
    (next : C → Protocol X Y A) (n : ℕ) (hn : ∀ c, (next c).cost ≤ n) :
    ∃ P : Protocol X Y A, P.cost ≤ bits C + n ∧
      ∀ x y, P.run x y = (next (s.read x y)).run x y := by
  obtain ⟨enc⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card C ≤ Fintype.card (Fin (bits C) → Bool) by
      rw [Fintype.card_pi_const,Fintype.card_bool]
      exact Nat.le_pow_clog (by decide) _)
  let dec := Function.invFun enc
  obtain ⟨P,hP,h⟩ := send_bits (bits C) (s.map enc) (fun b => next (dec b)) n (fun _ => hn _)
  refine ⟨P,hP,?_⟩
  intro x y
  rw [h,Speaker.map_read]
  exact congrArg (fun c => (next c).run x y) (Function.leftInverse_invFun enc.injective _)

variable [Fintype B] [Nonempty B] [Fintype M] [Nonempty M]

/-- Transmit the address, then transmit the selected table symbol. -/
theorem compile_query (D : Query I B A) :
    ∃ P : Protocol (I → M) (I × M → B) A, P.cost ≤ (bits M + bits B) * D.cost ∧
      ∀ x y, P.run x y = D.run (fun i => y (i,x i)) := by
  induction D with
  | answer a => exact ⟨.answer a,by simp [Protocol.cost,Query.cost],fun _ _ => rfl⟩
  | ask i next ih =>
    choose R hr using ih
    let n := (bits M + bits B) * univ.sup (fun b => (next b).cost)
    have hn (b) : (R b).cost ≤ n :=
      (hr b).1.trans (Nat.mul_le_mul_left _ (le_sup (f := fun b => (next b).cost) (mem_univ b)))
    choose Q hq using fun m : M => send_symbol
      (.bob (fun y : I × M → B => y (i,m))) R n hn
    obtain ⟨P,hP,h⟩ := send_symbol (.alice (fun x : I → M => x i)) Q _
      (fun m => (hq m).1)
    refine ⟨P,?_,?_⟩
    · rw [Query.cost,mul_add,mul_one,add_comm,add_assoc]
      exact hP
    · intro x y
      rw [h,(hq _).2,(hr _).2,Query.run]
      rfl

def Correct (R : (I → B) → A → Prop) (D : Query I B A) :=
  ∀ z, R z (D.run z)

def Communicates (R : (I → B) → A → Prop) (P : Protocol (I → M) (I × M → B) A) :=
  ∀ x y, liftIndex R x y (P.run x y)

variable [Fintype I] {R : (I → B) → A → Prop}

omit [Fintype I] [Nonempty B] in
private theorem read_set (S : Finset I) (f : (I → B) → A) (z : I → B) :
    ∃ D : Query I B A, D.cost ≤ S.card ∧
      ∀ w, D.run w = f (fun i => if i ∈ S then w i else z i) := by
  induction S using Finset.induction_on generalizing z with
  | empty => exact ⟨.answer (f z),by simp [Query.cost],fun _ => by simp [Query.run]⟩
  | @insert i S hi ih =>
    choose D hD using fun b : B => ih (Function.update z i b)
    refine ⟨.ask i D,?_,?_⟩
    · rw [Query.cost,card_insert_of_not_mem hi]
      exact Nat.succ_le_succ (Finset.sup_le fun b _ => (hD b).1)
    · intro w
      rw [Query.run,(hD _).2]
      apply congrArg f
      funext j
      by_cases h : j = i
      · subst j; simp
      · simp [h]

theorem query_exists (hR : ∀ z, ∃ a, R z a) : ∃ t, ∃ D : Query I B A,
    Correct R D ∧ D.cost ≤ t := by
  choose f hf using hR
  obtain ⟨D,hD,h⟩ := read_set univ f (fun _ => Classical.arbitrary B)
  refine ⟨_,D,?_,hD⟩
  intro z
  simpa [h] using hf z

def dq (hR : ∀ z, ∃ a, R z a) : ℕ := Nat.find (query_exists hR)

theorem query_spec (hR : ∀ z, ∃ a, R z a) :
    ∃ D : Query I B A, Correct R D ∧ D.cost ≤ dq hR := Nat.find_spec (query_exists hR)

theorem query_le (hR : ∀ z, ∃ a, R z a) {D : Query I B A} (h : Correct R D) :
    dq hR ≤ D.cost := Nat.find_min' (query_exists hR) ⟨D,h,le_rfl⟩

theorem comm_exists (M : Type) [Fintype M] [Nonempty M] (hR : ∀ z, ∃ a, R z a) :
    ∃ t, ∃ P : Protocol (I → M) (I × M → B) A, Communicates R P ∧ P.cost ≤ t := by
  obtain ⟨D,hD,_⟩ := query_spec hR
  obtain ⟨P,hP,h⟩ := compile_query (M := M) D
  refine ⟨_,P,?_,hP⟩
  intro x y
  rw [h]
  exact hD _

def dc (M : Type) [Fintype M] [Nonempty M] (hR : ∀ z, ∃ a, R z a) :=
  Nat.find (comm_exists M hR)

theorem comm_spec (M : Type) [Fintype M] [Nonempty M] (hR : ∀ z, ∃ a, R z a) :
    ∃ P : Protocol (I → M) (I × M → B) A, Communicates R P ∧ P.cost ≤ dc M hR :=
  Nat.find_spec (comm_exists M hR)

/-- The upper bounds of Theorems 6.1 and 7.5, with no restriction
on the width or the number of tables. -/
theorem deterministic_upper (M : Type) [Fintype M] [Nonempty M] (hR : ∀ z, ∃ a, R z a) :
    dc M hR ≤ (bits M + bits B) * dq hR := by
  obtain ⟨D,hD,hq⟩ := query_spec hR
  obtain ⟨P,hP,h⟩ := compile_query (M := M) D
  refine Nat.find_min' (comm_exists M hR) ⟨P,?_,hP.trans (Nat.mul_le_mul_left _ hq)⟩
  intro x y
  rw [h]
  exact hD _

theorem binary_upper (M : Type) [Fintype M] [Nonempty M] {R : (I → Bool) → A → Prop}
    (hR : ∀ z, ∃ a, R z a) :
    dc M hR ≤ (Nat.clog 2 (Fintype.card M) + 1) * dq hR := by
  have h : bits Bool = 1 := by rw [bits,Fintype.card_bool]; exact Nat.clog_eq_one le_rfl le_rfl
  simpa [h] using deterministic_upper M hR

end Comparison.Depth
