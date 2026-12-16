import Witness

/-!
Unrolling a deterministic single-tape binary Turing verifier. We index
tape coordinates relative to the head, so one transition translates
the tape by at most one position. A run of duration t needs only
the initial window [-t,t]. Hardwired symbols and witness projections
are the only allowed initializers. Acceptance reads one state at the
clock bound. A halted state can be given a self-loop.
-/
namespace Study003.Tape
open Compiler Gates Witness Witness.Tree
variable {I J : Type} {n m : ℕ}

structure Layer (n m : ℕ) where
  width : ℕ
  p : Circuit n width
  prev : Fin n → Fin width
  read : Fin m → Fin width

def layer : (m : ℕ) → (Fin m → Witness.Tree I) → {n : ℕ} → (I → Fin n) → Layer n m
  | 0,_,n,_ => ⟨n,.done,id,Fin.elim0⟩
  | m+1,ts,_,r =>
    let t := layer m (fun i => ts i.succ) r
    let a := (ts 0).build (t.prev ∘ r)
    ⟨a.k,join t.p a.p,a.prev ∘ t.prev, lookup a.root (a.prev ∘ t.read)⟩

theorem layer_eval (ts : Fin m → Witness.Tree I) (r : I → Fin n) (x : Env n) :
    (∀ i, (layer m ts r).p.eval x ((layer m ts r).prev i) = x i) ∧
    ∀ j, (layer m ts r).p.eval x ((layer m ts r).read j) = (ts j).eval (x ∘ r) := by
  induction m with
  | zero => exact ⟨fun _ => rfl,fun j => Fin.elim0 j⟩
  | succ m ih =>
    let t := layer m (fun i => ts i.succ) r
    obtain ⟨hp,he⟩ := ih (fun i => ts i.succ)
    obtain ⟨ha,hb⟩ := build_correct (ts 0) (t.prev ∘ r) (t.p.eval x)
    have h : t.p.eval x ∘ t.prev ∘ r = x ∘ r := funext fun _ => hp _
    rw [h] at hb
    simp only [layer,join_eval,Function.comp_apply,lookup_eq]
    refine ⟨fun i => (ha _).trans (hp i),?_⟩
    intro j
    cases j using Fin.cases with
    | zero => exact hb
    | succ i => exact (ha _).trans (he i)

theorem layer_size (ts : Fin m → Witness.Tree I) (r : I → Fin n)
    (b : ℕ) (h : ∀ j, (ts j).size ≤ b) : (layer m ts r).width ≤ n + m*b := by
  induction m with
  | zero => simp [layer]
  | succ m ih =>
    specialize ih (fun i => ts i.succ) (fun i => h i.succ)
    rw [layer,Nat.succ_mul]
    simp only [build_size]
    specialize h 0
    omega

section
variable {l : ℕ} (e : J ≃ Fin l)

def pack (ts : J → Witness.Tree I) (r : I → Fin n) : Plan n l :=
  let t := layer _ (ts ∘ e.symm) r
  ⟨t.width,t.p,t.read⟩

theorem pack_eval (ts : J → Witness.Tree I) (r : I → Fin n) (x : Env n) (j : J) :
    (pack e ts r).eval x (e j) = (ts j).eval (x ∘ r) := by
  have h := (layer_eval (ts ∘ e.symm) r x).2 (e j)
  rw [Function.comp_apply, Equiv.symm_apply_apply] at h
  exact h

theorem pack_size (ts : J → Witness.Tree I) (r : I → Fin n) (b : ℕ)
    (h : ∀ j, (ts j).size ≤ b) : (pack e ts r).width ≤ n + l*b :=
  layer_size (ts ∘ e.symm) r b (fun _ => h _)

end

structure Machine (s : ℕ) where
  start : Fin s
  accept : Fin s
  next : Fin s → Bool → Fin s
  write : Fin s → Bool → Bool
  move : Fin s → Bool → ℤ
  local_move : ∀ i b, -1 ≤ move i b ∧ move i b ≤ 1

structure Config (s : ℕ) where
  state : Fin s
  tape : ℤ → Bool

variable {s w : ℕ} (M : Machine s)

def tick (c : Config s) : Config s :=
  let b := c.tape 0
  ⟨M.next c.state b, fun z =>
    let old := z + M.move c.state b
    if old = 0 then M.write c.state b else c.tape old⟩

abbrev Init (w : ℕ) := ℤ → (Bool ⊕ Fin w)

def initial (h : Init w) (x : Env w) : Config s :=
  ⟨M.start, fun z => Sum.elim id x (h z)⟩

def accepts (t : ℕ) (h : Init w) (x : Env w) :=
  ((tick M)^[t] (initial M h x)).state = M.accept

instance decAccepts (t : ℕ) (h : Init w) (x : Env w) : Decidable (accepts M t h x) :=
  inferInstanceAs (Decidable (((tick M)^[t] (initial M h x)).state = M.accept))

def count (t : ℕ) (h : Init w) := Fintype.card {x : Env w // accepts M t h x}

abbrev Reg (s t : ℕ) := Fin s ⊕ Fin (2*t+1)

/-- States occupy the first s registers. Tape cells are ordered from -t to t. -/
def register (s t : ℕ) : Reg s t ≃ Fin (s + (2*t+1)) := finSumFinEquiv

/-- State-major dispatch, with the false symbol followed by true. -/
def casesList (s : ℕ) : List (Fin s × Bool) :=
  List.finRange s ×ˢ [false,true]

theorem cases_mem (a : Fin s × Bool) : a ∈ casesList s := by
  obtain ⟨i,b⟩ := a
  cases b <;> simp [casesList,List.mem_product]

theorem cases_len (s : ℕ) : (casesList s).length = s*2 := by
  simp [casesList,List.length_product]

def idx (t : ℕ) (z : ℤ) : Fin (2*t+1) :=
  ⟨min (t+z).toNat (2*t),Nat.lt_succ_of_le (min_le_right _ _)⟩

def atPos (t : ℕ) (i : Fin (2*t+1)) : ℤ := (i.val : ℤ) - t

theorem locate (t : ℕ) (z : ℤ) (lo : -(t : ℤ) ≤ z) (hi : z ≤ t) :
    atPos t (idx t z) = z := by
  simp only [atPos,idx]
  omega

def first (t : ℕ) (h : Init w) : Reg s t → Witness.Tree (Fin w)
  | .inl i => .const (decide (i = M.start))
  | .inr i =>
    match h (atPos t i) with
    | .inl b => .const b
    | .inr j => .var j

/-- Which one of the 2s state/symbol branches is active? -/
def branch (t : ℕ) (a : Fin s × Bool) : Witness.Tree (Reg s t) :=
  let head := Witness.Tree.var (.inr (idx t 0) : Reg s t)
  .both (.var (.inl a.1)) (if a.2 then head else .inv head)

def action (t : ℕ) (a : Fin s × Bool) : Reg s t → Witness.Tree (Reg s t)
  | .inl i => .const (decide (i = M.next a.1 a.2))
  | .inr i =>
    let old := atPos t i + M.move a.1 a.2
    if old = 0 then .const (M.write a.1 a.2) else .var (.inr (idx t old))

def nextBit (t : ℕ) (j : Reg s t) : Witness.Tree (Reg s t) :=
  all (fun a => .inv (.both (branch t a) (.inv (action M t a j)))) (casesList s)


variable {t : ℕ}

def Agrees (x : Reg s t → Bool) (c : Config s) (r : ℕ) :=
  (∀ i, x (.inl i) = true ↔ i = c.state) ∧
  ∀ z : ℤ, -(r : ℤ) ≤ z → z ≤ r → x (.inr (idx t z)) = c.tape z

theorem first_correct (t : ℕ) (h : Init w) (x : Env w) :
    Agrees (fun j => (first M t h j).eval x) (initial M h x) t := by
  constructor
  · intro i
    simp [first,eval,initial]
  · intro z lo hi
    simp only [first,initial,locate t z lo hi]
    cases h z <;> rfl

theorem branch_correct {x : Reg s t → Bool} {c : Config s} {r : ℕ}
    (h : Agrees x c r) (a : Fin s × Bool) :
    (branch t a).eval x = true ↔ a = (c.state,c.tape 0) := by
  obtain ⟨i,b⟩ := a
  have hh := h.2 0 (by omega) (by omega)
  cases b <;> cases hb : c.tape 0 <;> simp [branch,eval,h.1,hh,hb]

theorem next_eval {x : Reg s t → Bool} {c : Config s} {r : ℕ}
    (h : Agrees x c r) (j : Reg s t) :
    (nextBit M t j).eval x = (action M t (c.state,c.tape 0) j).eval x := by
  apply Bool.eq_iff_iff.mpr
  rw [nextBit, all_eval]
  simp only [cases_mem, forall_true_left,eval,Bool.not_eq_true', Bool.and_eq_false_iff,
    Bool.not_eq_false']
  constructor
  · intro he
    rcases he (c.state,c.tape 0) with hz|ho
    · exact False.elim (Bool.noConfusion (hz.symm.trans ((branch_correct h _).mpr rfl)))
    · exact ho
  · intro he a
    by_cases ha : a = (c.state,c.tape 0)
    · exact .inr (ha.symm ▸ he)
    · exact .inl (Bool.eq_false_iff.mpr (mt (branch_correct h a).mp ha))

theorem tick_correct {x : Reg s t → Bool} {c : Config s} {r : ℕ}
    (h : Agrees x c (r+1)) (hr : r ≤ t) :
    Agrees (fun j => (nextBit M t j).eval x) (tick M c) r := by
  constructor
  · intro i
    dsimp only
    rw [next_eval M h]
    simp [action,eval,tick]
  · intro z lo hi
    dsimp only
    rw [next_eval M h]
    have hm := M.local_move c.state (c.tape 0)
    simp only [action, tick, locate t z (by omega) (by omega)]
    split
    · rfl
    · exact h.2 _ (by omega) (by omega)


def initPlan (t : ℕ) (h : Init w) : Plan w (s + (2*t+1)) :=
  pack (register s t) (first M t h) id

def stepPlan (t : ℕ) : Plan (s + (2*t+1)) (s + (2*t+1)) :=
  pack (register s t) (nextBit M t) (register s t)

def verifier (t : ℕ) (h : Init w) : Verifier :=
  ⟨w, s + (2*t+1), initPlan M t h, stepPlan M t, t,
    register s t (.inl M.accept)⟩

theorem simulate (t : ℕ) (h : Init w) (x : Env w) (u : ℕ) (hu : u ≤ t) :
    Agrees (((stepPlan M t).eval^[u] ((initPlan M t h).eval x)) ∘ register s t)
      ((tick M)^[u] (initial M h x)) (t-u) := by
  induction u with
  | zero =>
    rw [Function.iterate_zero_apply, Function.iterate_zero_apply,Nat.sub_zero]
    have he : (initPlan M t h).eval x ∘ register s t =
        fun j => (first M t h j).eval x := funext fun j => pack_eval (register s t) _ id x j
    rw [he]
    exact first_correct _ _ _ _
  | succ u ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    specialize ih (by omega)
    rw [show t-u = (t-(u+1))+1 by omega] at ih
    let y := (stepPlan M t).eval^[u] ((initPlan M t h).eval x)
    have he : (stepPlan M t).eval y ∘ register s t =
        fun j => (nextBit M t j).eval (y ∘ register s t) :=
      funext fun j => pack_eval (register s t) _ _ y j
    rw [he]
    exact tick_correct M ih (by omega)

theorem check_iff (t : ℕ) (h : Init w) (x : Env w) :
    (verifier M t h).check x = true ↔ accepts M t h x := by
  exact ((simulate M t h x t le_rfl).1 M.accept).trans eq_comm

theorem count_eq (t : ℕ) (h : Init w) :
    (verifier M t h).count = count M t h := by
  apply Fintype.card_congr
  exact (Equiv.refl _).subtypeEquiv (check_iff M t h)


theorem first_size (t : ℕ) (h : Init w) (j : Reg s t) : (first M t h j).size ≤ 1 := by
  cases j with
  | inl => exact le_rfl
  | inr i => rw [first]; cases h (atPos t i) <;> simp [size]

theorem next_size (t : ℕ) (j : Reg s t) : (nextBit M t j).size ≤ 1 + (s*2)*7 := by
  have hb (a : Fin s × Bool) : (branch t a).size ≤ 2 := by
    obtain ⟨i,b⟩ := a
    cases b <;> simp [branch,size]
  have ha (a : Fin s × Bool) : (action M t a j).size ≤ 1 := by
    cases j with
    | inl => exact le_rfl
    | inr i =>
      simp only [action]
      split <;> simp [size]
  unfold nextBit
  have h := all_size
    (fun a => .inv (.both (branch t a) (.inv (action M t a j)))) (casesList s) (b := 6)
    (fun a => by simp only [size]; specialize ha a; specialize hb a; omega)
  simpa only [cases_len] using h

/-- A linear bound in witness width and clock for each fixed machine. -/
def bound (s t w : ℕ) := w + (s + (2*t+1))*(2 + (s*2)*7)

theorem bounded (t : ℕ) (h : Init w) :
    (verifier M t h).Bounded (bound s t w) := by
  have hi := pack_size (register s t) _ id 1 (first_size M t h)
  have hs := pack_size (register s t) _ (register s t) _ (next_size M t)
  have h₁ : (initPlan M t h).width ≤ w + (s + (2*t+1)) := by
    exact hi.trans (by rw [mul_one])
  have h₂ : (stepPlan M t).width ≤ (s + (2*t+1)) + (s + (2*t+1))*(1 + s*2*7) := by
    exact hs
  change (initPlan M t h).width ≤ _ ∧ (stepPlan M t).width ≤ _ ∧ t ≤ _
  unfold bound
  rw [Nat.mul_add,Nat.mul_one] at h₂
  rw [Nat.mul_add,Nat.mul_two]
  omega

variable {s' w' : ℕ} (N : Machine s') (u : ℕ) (h : Init w) (g : Init w')

/-- Reduction of a pair of finite clocked tape-verifier counts. The same
output works for strict comparison and equality, and remains correct if
one or both verifiers reject every witness. -/
theorem compile (t : ℕ) :
    let p := verifier M t h
    let q := verifier N u g
    let b := Verifier.bound (bound s t w + bound s' u w')
    Normal (p.blocks q) ∧ Fintype.card (p.Indices q) ≤ 3*b ∧
    (p.blocks q).length ≤ 4*b ∧
    Link.gap (p.designated q) (p.blocks q) = (count M t h : ℝ) - count N u g := by
  dsimp only
  have hp := bounded M t h
  have hq := bounded N u g
  let b := bound s t w + bound s' u w'
  have a : (verifier M t h).Bounded b := by
    unfold b Verifier.Bounded at *
    omega
  have c : (verifier N u g).Bounded b := by
    unfold b Verifier.Bounded at *
    omega
  obtain ⟨hv,hl⟩ := Verifier.polynomial_size _ _ a c
  exact ⟨Verifier.bounded_occurrence _ _,hv,hl,by rw [Verifier.gap_eq,count_eq,count_eq]⟩

#print axioms layer_eval
#print axioms simulate
#print axioms count_eq
#print axioms bounded
#print axioms compile

end Study003.Tape
