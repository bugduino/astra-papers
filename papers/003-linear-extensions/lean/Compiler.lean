import Gates
import LinkAssembly
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.BigOperators

/-!
A finite compiler for two witness circuits with their instance already
hardwired. All row coordinates are placeholders. Only literal incidence
and signs enter the signed count.
-/
namespace Study003.Compiler
noncomputable section
open scoped Classical
open Gates Link

variable {V : Type} {n m : ℕ}

def sat (x : V → Bool) (bs : List (Block V)) := ∀ b ∈ bs, b.row.holds x

@[simp] theorem sat_append (x : V → Bool) (a b : List (Block V)) :
    sat x (a ++ b) ↔ sat x a ∧ sat x b := by
  simp only [sat, List.mem_append]
  exact ⟨fun h => ⟨fun i hi => h i (.inl hi), fun i hi => h i (.inr hi)⟩,
    fun ⟨f,g⟩ i hi => hi.elim (f i) (g i)⟩

@[simp] theorem sat_cons (x : V → Bool) (a : Block V) (b : List (Block V)) :
    sat x (a :: b) ↔ a.row.holds x ∧ sat x b := List.forall_mem_cons

@[simp] theorem sat_nil (x : V → Bool) : sat x [] := by simp [sat]

def vars (b : Block V) : List V :=
  match b.row with
  | .one _ x => [x.var]
  | .two _ _ x y => [x.var,y.var]
  | .three _ _ _ _ x y z => [x.var,y.var,z.var]

def Normal (bs : List (Block V)) : Prop :=
  ∀ v : V, 1 ≤ (bs.flatMap vars).count v ∧ (bs.flatMap vars).count v ≤ 3

def pos (a : V) : Atom V := ⟨a,true⟩
def neg (a : V) : Atom V := ⟨a,false⟩
def one (a : Atom V) : Block V := ⟨3/8,5/8,.one samplePair a⟩
def two (a b : Atom V) : Block V := ⟨3/8,5/8,.two samplePair samplePair a b⟩
def three (a b c : Atom V) : Block V :=
  ⟨3/8,5/8,.three samplePair samplePair samplePair samplePair a b c⟩

@[simp] theorem read_pos (x : V → Bool) (a : V) : (pos a).read x = x a := rfl
@[simp] theorem read_neg (x : V → Bool) (a : V) : (neg a).read x = !(x a) := rfl
@[simp] theorem one_holds (x : V → Bool) (a : Atom V) :
    (one a).row.holds x ↔ row [a.read x] := by simp [one, Row.holds, row, ones]
@[simp] theorem two_holds (x : V → Bool) (a b : Atom V) :
    (two a b).row.holds x ↔ row [a.read x,b.read x] := by simp [two, Row.holds, row, ones]
@[simp] theorem three_holds (x : V → Bool) (a b c : Atom V) :
    (three a b c).row.holds x ↔ row [a.read x,b.read x,c.read x] := by
  simp [three, Row.holds, row, ones, add_assoc]

/-- The gate's output occupies slot zero. AND has five more slots,
for the four indicators and the split bit. -/
def Local : Op n → Type
  | .const _ | .neg _ => Unit
  | .conj _ _ => Fin 6

def out : (g : Op n) → Local g
  | .const _ | .neg _ => ()
  | .conj _ _ => (0 : Fin 6)

def truth (a b : Bool) : Fin 6 → Bool := fun i =>
  match i.val with
  | 0 => a && b
  | 1 => !a && !b
  | 2 => !a && b
  | 3 => a && !b
  | 4 => a && b
  | _ => a

def localFill : (g : Op n) → Env n → Local g → Bool
  | .const a, _, _ => a
  | .neg i, ρ, _ => !ρ i
  | .conj i j, ρ, k => truth (ρ i) (ρ j) k

theorem local_out (g : Op n) (ρ : Env n) : localFill g ρ (out g) = g.eval ρ := by
  cases g <;> rfl


def gate (w : Fin n → V) : (g : Op n) → (Local g → V) → List (Block V)
  | .const a, f => [one ⟨f (),a⟩]
  | .neg i, f => [two (pos (w i)) (pos (f ()))]
  | .conj i j, f =>
    let f : Fin 6 → V := f
    [three (pos (f 1)) (pos (f 2)) (pos (f 5)),
     three (neg (f 5)) (pos (f 3)) (pos (f 4)),
     two (neg (f 0)) (pos (f 4)),
     three (neg (w i)) (pos (f 3)) (pos (f 4)),
     three (neg (w j)) (pos (f 2)) (pos (f 4))]

theorem all_six (x y : Fin 6 → Bool) :
    x = y ↔ x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2 ∧ x 3 = y 3 ∧ x 4 = y 4 ∧ x 5 = y 5 := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨a,b,c,d,e,f⟩
    funext i
    have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 :=
      (by decide : ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) i
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

theorem gate_iff (w : Fin n → V) (g : Op n) (f : Local g → V) (x : V → Bool) :
    sat x (gate w g f) ↔ x ∘ f = localFill g (x ∘ w) := by
  cases g with
  | const a =>
    change Unit → V at f
    cases a <;> simp [gate, pin, Atom.read, funext_iff, localFill, Local] <;> exact ⟨fun h _ => h, fun h => h ()⟩
  | neg i =>
    change Unit → V at f
    simp [gate, negation, funext_iff, localFill, Local]
    exact ⟨fun h _ => h, fun h => h ()⟩
  | conj i j =>
    change Fin 6 → V at f
    let a := x (w i)
    let b := x (w j)
    let t : AndWitness := ⟨x (f 0), x (f 1), x (f 2), x (f 3), x (f 4), x (f 5)⟩
    simp only [gate, sat_cons, sat_nil, and_true, three_holds, two_holds, read_pos, read_neg]
    rw [← and_assoc, show (x ∘ f = localFill (Op.conj i j) (x ∘ w)) ↔
      (x ∘ f : Fin 6 → Bool) = truth a b from Iff.rfl, all_six]
    change andNormalized a b t ↔ _
    rw [and_normalized]
    simp only [andCanonical, t, AndWitness.mk.injEq]
    rfl


def Extra : {n m : ℕ} → Circuit n m → Type
  | _,_,.done => Empty
  | _,_,.step g p => Local g ⊕ Extra p

instance localFinite (g : Op n) : Fintype (Local g) := by
  cases g <;> unfold Local <;> infer_instance

def extraFinite : {n m : ℕ} → (p : Circuit n m) → Fintype (Extra p)
  | _,_,.done => inferInstanceAs (Fintype Empty)
  | _,_,.step g p => by
    letI := extraFinite p
    exact inferInstanceAs (Fintype (Local g ⊕ Extra p))

attribute [instance] extraFinite

/-- Select exactly one earlier wire, even through nested environments. -/
def cons (a : V) (w : Fin n → V) : Fin (n+1) → V
  | ⟨0,_⟩ => a
  | ⟨i+1,h⟩ => w ⟨i,Nat.lt_of_succ_lt_succ h⟩

theorem cons_eq (a : V) (w : Fin n → V) :
    cons a w = Fin.cons (α := fun _ => V) a w := by
  funext i
  cases i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ] <;> rfl

theorem read_cons (x : V → Bool) (a : V) (w : Fin n → V) :
    x ∘ cons a w = push (x a) (x ∘ w) := by
  funext i
  cases i using Fin.cases <;> simp [cons_eq, push]

def rows : {n m : ℕ} → (p : Circuit n m) → (Fin n → V) → (Extra p → V) → List (Block V)
  | _,_,.done,_,_ => []
  | _,_,.step g p,w,f =>
    gate w g (fun j => f (.inl j)) ++
      rows p (cons (f (.inl (out g))) w) (fun j => f (.inr j))

def wires : {n m : ℕ} → (p : Circuit n m) → (Fin n → V) → (Extra p → V) → Fin m → V
  | _,_,.done,w,_ => w
  | _,_,.step g p,w,f =>
    wires p (cons (f (.inl (out g))) w) (fun j => f (.inr j))

def fill : {n m : ℕ} → (p : Circuit n m) → Env n → Extra p → Bool
  | _,_,.done,_,i => Empty.elim i
  | _,_,.step g p,ρ,i => Sum.elim (localFill g ρ) (fill p (push (g.eval ρ) ρ)) i

theorem rows_correct (p : Circuit n m) (w : Fin n → V) (f : Extra p → V) (x : V → Bool) :
    sat x (rows p w f) ↔ x ∘ f = fill p (x ∘ w) := by
  induction p with
  | done =>
    refine iff_of_true (sat_nil _) ?_
    funext j
    exact Empty.elim j
  | step g p ih =>
    rw [rows, sat_append, gate_iff, ih, read_cons]
    constructor
    · rintro ⟨a,b⟩
      have t := congrFun a (out g)
      rw [Function.comp_apply, local_out] at t
      rw [t] at b
      funext i
      change Local g ⊕ Extra p at i
      cases i with
      | inl j => exact congrFun a j
      | inr j => exact congrFun b j
    · intro h
      have a : x ∘ (fun j => f (.inl j)) = localFill g (x ∘ w) :=
        funext fun j => congrFun h (.inl j)
      have t := congrFun a (out g)
      rw [Function.comp_apply, local_out] at t
      rw [t]
      exact ⟨a, funext fun j => congrFun h (.inr j)⟩

theorem wires_correct (p : Circuit n m) (w : Fin n → V) (f : Extra p → V) (x : V → Bool)
    (h : sat x (rows p w f)) :
    x ∘ wires p w f = p.eval (x ∘ w) := by
  induction p with
  | done => rfl
  | step g p ih =>
    rw [rows, sat_append, gate_iff] at h
    have t := congrFun h.1 (out g)
    rw [Function.comp_apply, local_out] at t
    rw [wires, ih _ _ h.2, read_cons, t, Circuit.eval]

theorem rows_size (p : Circuit n m) (w : Fin n → V) (f : Extra p → V) :
    (rows p w f).length ≤ 5 * (m-n) ∧ Fintype.card (Extra p) ≤ 6 * (m-n) ∧ n ≤ m := by
  induction p with
  | done =>
    change 0 ≤ _ ∧ Fintype.card Empty ≤ _ ∧ _
    simp
  | @step n m g p ih =>
    rw [rows, List.length_append]
    specialize ih (cons (f (.inl (out g))) w) (fun j => f (.inr j))
    have hg : (gate w g (fun j => f (.inl j))).length ≤ 5 := by
      cases g <;> simp [gate]
    have he : Fintype.card (Local g) ≤ 6 := by cases g <;> unfold Local <;> simp
    have eq : Fintype.card (Extra (.step g p)) = Fintype.card (Local g) + Fintype.card (Extra p) :=
      Fintype.card_sum
    rw [eq]
    omega


theorem forbid : ∀ a b t : Bool,
    row [a,b,t] ↔ (a = true → b = false) ∧ t = !(a || b) := by decide

abbrev Side (p : Circuit n m) := Fin n ⊕ Extra p ⊕ Option (Fin n)

def input (p : Circuit n m) (x : Side p → Bool) : Env n := fun i => x (.inl i)

/-- The inactive witness must be all zero. The active side must accept.
The slack of each binary exclusion is uniquely determined. -/
def side (p : Circuit n m) (i : Fin m) (active : Atom V) (w : Side p → V) : List (Block V) :=
  let u := fun j => w (.inl j)
  let f := fun j => w (.inr (.inl j))
  let t := fun j => w (.inr (.inr j))
  rows p u f ++ [three active (neg (wires p u f i)) (pos (t none))] ++
    (List.finRange n).map (fun j => three active.neg (pos (u j)) (pos (t (some j))))

def canonical (p : Circuit n m) (i : Fin m) (a : Bool) (ρ : Env n) : Side p → Bool
  | .inl j => ρ j
  | .inr (.inl j) => fill p ρ j
  | .inr (.inr none) => !(a || !(p.eval ρ i))
  | .inr (.inr (some j)) => !(!a || ρ j)

def valid (p : Circuit n m) (i : Fin m) (a : Bool) (ρ : Env n) : Prop :=
  (a = true → p.eval ρ i = true) ∧ (a = false → ρ = fun _ => false)

theorem side_correct (p : Circuit n m) (i : Fin m) (active : Atom V)
    (w : Side p → V) (x : V → Bool) :
    sat x (side p i active w) ↔
      valid p i (active.read x) (input p (x ∘ w)) ∧
      x ∘ w = canonical p i (active.read x) (input p (x ∘ w)) := by
  let u := fun j => w (.inl j)
  let f := fun j => w (.inr (.inl j))
  let t := fun j => w (.inr (.inr j))
  let a := active.read x
  let ρ := input p (x ∘ w)
  have he : sat x (side p i active w) ↔
      (sat x (rows p u f) ∧ ((a = true → x (wires p u f i) = true) ∧
        x (t none) = !(a || !(x (wires p u f i))))) ∧
      ∀ j, (a = false → ρ j = false) ∧ x (t (some j)) = !(!a || ρ j) := by
    simp only [side, sat_append, sat_cons, sat_nil, and_true]
    simp [sat, List.mem_finRange, Atom.neg_read, forbid, u, f, t, a, ρ, input]
  rw [he]
  constructor
  · rintro ⟨⟨hg,ho,ht⟩,hp⟩
    have e : x (wires p u f i) = p.eval ρ i := congrFun (wires_correct p u f x hg) i
    rw [e] at ho ht
    refine ⟨⟨ho,fun ha => funext fun j => (hp j).1 ha⟩,?_⟩
    funext j
    rcases j with j|j|(_|j)
    · rfl
    · exact congrFun ((rows_correct p u f x).mp hg) j
    · exact ht
    · exact (hp j).2
  · rintro ⟨⟨ho,hu⟩,h⟩
    have hg : sat x (rows p u f) :=
      (rows_correct p u f x).mpr (funext fun j => congrFun h (.inr (.inl j)))
    have e : x (wires p u f i) = p.eval ρ i := congrFun (wires_correct p u f x hg) i
    rw [e]
    exact ⟨⟨hg,ho,congrFun h (.inr (.inr none))⟩,
      fun j => ⟨fun ha => congrFun (hu ha) j,congrFun h (.inr (.inr (some j)))⟩⟩


theorem gap_sat [Fintype V] (s : V) (bs : List (Block V)) :
    gap s bs = ∑ x : {x : V → Bool // sat x bs}, polarity (x.val s) := by
  symm
  unfold gap
  apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
  · intro x hx
    exact if_neg (fun h => hx ⟨⟨x,h⟩,rfl⟩)
  · intro x
    exact (if_pos x.property).symm

variable {k l : ℕ} (p : Circuit n m) (q : Circuit k l) (i : Fin m) (j : Fin l)

abbrev Vars := Option (Side p ⊕ Side q)

def left (v : Side p) : Vars p q := some (.inl v)
def right (v : Side q) : Vars p q := some (.inr v)

/-- The sign bit is false for p and true for q. The witness register consists of
two disjoint pieces. Only the chosen piece can have nonzero entries. -/
def system : List (Block (Vars p q)) :=
  side p i (neg none) (left p q) ++ side q j (pos none) (right p q)

def assignment (b : Bool) (ρ : Env n) (η : Env k) : Vars p q → Bool
  | none => b
  | some (.inl v) => canonical p i (!b) ρ v
  | some (.inr v) => canonical q j b η v

theorem assignment_iff (b : Bool) (ρ : Env n) (η : Env k) :
    sat (assignment p q i j b ρ η) (system p q i j) ↔
      valid p i (!b) ρ ∧ valid q j b η := by
  rw [system, sat_append, side_correct, side_correct]
  exact ⟨fun h => ⟨h.1.1,h.2.1⟩, fun h => ⟨⟨h.1,rfl⟩,⟨h.2,rfl⟩⟩⟩

abbrev Source := p.Accepted i ⊕ q.Accepted j

def assign : Source p q i j → {x : Vars p q → Bool // sat x (system p q i j)}
  | .inl ρ => ⟨assignment p q i j false ρ.val (fun _ => false), by
      rw [assignment_iff]
      simp [valid,ρ.property]⟩
  | .inr η => ⟨assignment p q i j true (fun _ => false) η.val, by
      rw [assignment_iff]
      simp [valid,η.property]⟩

theorem assign_bijective : Function.Bijective (assign p q i j) := by
  constructor
  · rintro (a|a) (b|b) h
    · exact congrArg Sum.inl (Subtype.ext (funext fun t =>
        congrFun (congrArg Subtype.val h) (left p q (.inl t))))
    · have he : false = true := congrFun (congrArg Subtype.val h) none
      cases he
    · have he : true = false := congrFun (congrArg Subtype.val h) none
      cases he
    · exact congrArg Sum.inr (Subtype.ext (funext fun t =>
        congrFun (congrArg Subtype.val h) (right p q (.inl t))))
  · rintro ⟨x,hx⟩
    rw [system, sat_append, side_correct, side_correct, read_neg, read_pos] at hx
    let ρ := input p (x ∘ left p q)
    let η := input q (x ∘ right p q)
    have he : x = assignment p q i j (x none) ρ η := by
      funext a
      rcases a with _|a|a
      · rfl
      · exact congrFun hx.1.2 a
      · exact congrFun hx.2.2 a
    cases hb : x none with
    | false =>
      have hz : η = fun _ => false := hx.2.1.2 hb
      have ha : p.eval ρ i = true := hx.1.1.1 (by simp [hb])
      rw [hb,hz] at he
      exact ⟨.inl ⟨ρ,ha⟩, Subtype.ext he.symm⟩
    | true =>
      have hz : ρ = fun _ => false := hx.1.1.2 (by simp [hb])
      have ha : q.eval η j = true := hx.2.1.1 hb
      rw [hb,hz] at he
      exact ⟨.inr ⟨η,ha⟩, Subtype.ext he.symm⟩

def difference : ℤ := (Fintype.card (p.Accepted i) : ℤ) - Fintype.card (q.Accepted j)

theorem system_gap :
    gap none (system p q i j) = (difference p q i j : ℝ) := by
  rw [gap_sat]
  let e := Equiv.ofBijective _ (assign_bijective p q i j)
  rw [← e.sum_comp, Fintype.sum_sum_type]
  change (∑ _ : p.Accepted i, (1:ℝ)) + (∑ _ : q.Accepted j, (-1:ℝ)) = _
  simp [difference, sub_eq_add_neg]

theorem side_size (a : Atom V) (w : Side p → V) :
    (side p i a w).length ≤ 5*(m-n) + 1 + n ∧
    Fintype.card (Side p) ≤ 6*(m-n) + 2*n + 1 := by
  have h := rows_size p (fun j => w (.inl j)) (fun j => w (.inr (.inl j)))
  simp only [side, List.length_append, List.length_map, List.length_finRange,
    List.length_cons, List.length_nil, Side, Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
  omega

theorem system_size :
    (system p q i j).length ≤ 5*((m-n)+(l-k)) + (n+k) + 2 ∧
    Fintype.card (Vars p q) ≤ 6*((m-n)+(l-k)) + 2*(n+k) + 3 := by
  have hl := side_size p i (neg none) (left p q)
  have hr := side_size q j (pos none) (right p q)
  rw [system, List.length_append, Fintype.card_option, Fintype.card_sum]
  omega

#print axioms rows_correct
#print axioms assign_bijective
#print axioms system_gap
#print axioms system_size
end
end Study003.Compiler
