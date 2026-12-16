import Emit

/-!
Straight-line construction. A wire contains a physical circuit and its
signed specification in parallel. Reading an earlier wire is free, while
the constructors of new signed nodes are charged one each. In particular
the cost of an installed subnetwork is not charged again on every use.
All network-building functions in this module are executable.
-/
namespace Hazard.Build
variable {I J : Type}

structure Wire (I : Type) where
  model : E I
  net : Circuit I
  correct : net = model.realize
  cost : ℕ

def ref (x : Wire I) : Wire I := {x with cost := 0}
def con (b : Bool) : Wire I := ⟨.con b,.con b,rfl,1⟩
def lit (i : I) (a : Bool) : Wire I := ⟨.lit i a,(E.lit i a).realize,rfl,1⟩
def gate (b : Bool) (x y : Wire I) : Wire I :=
  ⟨.gate b x.model y.model,.gate b x.net y.net,by rw [x.correct,y.correct,E.realize],
    x.cost+y.cost+1⟩

def Pays (B : Finset (E I)) (x : Wire I) := x.model.extra B ≤ x.cost

theorem pays_con (B : Finset (E I)) (b : Bool) : Pays B (con b) :=
  (extra_le_size _ _).trans (by simp [con,E.size,E.nodes])
theorem pays_lit (B : Finset (E I)) (i : I) (a : Bool) : Pays B (lit i a) :=
  (extra_le_size _ _).trans (by simp [lit,E.size,E.nodes])
theorem pays_gate {B : Finset (E I)} {x y : Wire I} (b : Bool) (hx : Pays B x) (hy : Pays B y) :
    Pays B (gate b x y) :=
  (gate_cost b x.model y.model B).trans (Nat.add_le_add_right (Nat.add_le_add hx hy) 1)

def join (b : Bool) (f : J → Wire I) : List J → Wire I
  | [] => con (!b)
  | j :: l => gate b (f j) (join b f l)

theorem join_cost (b : Bool) {f : J → Wire I} (l : List J) {m : ℕ}
    (h : ∀ j, (f j).cost ≤ m) : (join b f l).cost ≤ l.length*(m+1)+1 := by
  induction l with
  | nil => simp [join,con]
  | cons j l ih =>
    rw [join,List.length_cons,Nat.succ_mul]
    change (f j).cost + (join b f l).cost + 1 ≤ _
    have := h j
    omega

theorem join_pays (b : Bool) {f : J → Wire I} (l : List J) {B : Finset (E I)}
    (h : ∀ j, Pays B (f j)) : Pays B (join b f l) := by
  induction l with
  | nil => exact pays_con _ _
  | cons j l ih => exact pays_gate b (h j) ih

theorem join_ok (b : Bool) {v : Bool} {w : Word I} {f : J → Wire I} (l : List J)
    (j : J) (member : v = b → j ∈ l)
    (good : ∀ r, (v = b → j = r) → (f r).model.stable w v) :
    (join b f l).model.stable w v := by
  induction l with
  | nil =>
    have hv : v ≠ b := fun he => List.not_mem_nil (member he)
    exact (bool_opp hv).symm
  | cons r l ih =>
    change (E.gate b (f r).model (join b f l).model).stable w v
    rw [E.stable]
    split
    next hv =>
      rcases List.mem_cons.mp (member hv) with he|hl
      · exact Or.inl (good r (fun _ => he))
      · exact Or.inr (ih (fun _ => hl))
    next hv =>
      exact ⟨good r (fun he => (hv he).elim),ih (fun he => (hv he).elim)⟩

def duel (l : List J) (f : J → J → Wire I) :=
  join true (fun j => join false (f j) l) l

theorem duel_cost {f : J → J → Wire I} (l : List J) {m : ℕ} (h : ∀ x y, (f x y).cost ≤ m) :
    (duel l f).cost ≤ exchange l.length m :=
  join_cost _ _ fun j => join_cost _ _ (h j)

theorem duel_pays {f : J → J → Wire I} (l : List J) {B : Finset (E I)}
    (h : ∀ x y, Pays B (f x y)) : Pays B (duel l f) :=
  join_pays _ _ fun j => join_pays _ _ (h j)

theorem duel_ok {v : Bool} {w : Word I} {f : J → J → Wire I}
    {l : List J} (j : J) (mem : j ∈ l)
    (h : ∀ x y, j = (if v then x else y) → (f x y).model.stable w v) :
    (duel l f).model.stable w v := by
  apply join_ok true l j (fun _ => mem)
  intro x hx
  apply join_ok false l j (fun _ => mem)
  intro y hy
  apply h
  cases v
  · exact hy rfl
  · exact hx rfl

/-- Two live parity outputs at each step. An earlier output used by
both new gates is a single installed wire. -/
def xorWire (i : I) (h : Bool → Wire I) (a : Bool) :=
  gate true (gate false (lit i true) (ref (h (!a)))) (gate false (lit i false) (ref (h a)))

def twins : List I → Wire I × Wire I
  | [] => (con true,con false)
  | i :: l =>
    let z := twins l
    let h := fun b : Bool => if b then z.2 else z.1
    (xorWire i h false,xorWire i h true)

def pick (z : Wire I × Wire I) (a : Bool) := if a then z.2 else z.1
def parityWire (l : List I) (a : Bool) : Wire I :=
  {pick (twins l) a with cost := 10*l.length+2}

theorem twin_model (i : I) (l : List I) (a : Bool) :
    (pick (twins (i::l)) a).model = xor_step i (fun b => (pick (twins l) b).model) a := by
  cases a <;> rfl

theorem parity_cost (l : List I) (a : Bool) :
    (parityWire l a).cost = 10*l.length+2 := rfl

open Classical in
theorem parity_pays (l : List I) (a : Bool) (B : Finset (E I)) :
    Pays B (parityWire l a) := by
  let h (l : List I) (b : Bool) := (pick (twins l) b).model
  have bound : (BudgetPair (h l)).card ≤ 10*l.length+2 := by
    induction l with
    | nil =>
      apply (Finset.card_union_le _ _).trans
      simp [h,pick,twins,con,E.nodes]
    | cons i l ih =>
      apply (pair_wire_cost _ (BudgetPair (h l))).trans
      have hh (a) : (h (i::l) a).extra (BudgetPair (h l)) ≤ 5 := by
        unfold h
        rw [twin_model]
        exact xor_step_cost _ _ _
      rw [List.length_cons]
      have := hh true
      have := hh false
      omega
  have sub : (h l a).nodes ⊆ BudgetPair (h l) := by
    cases a
    · exact Finset.subset_union_right
    · exact Finset.subset_union_left
  exact (extra_le_size _ _).trans ((Finset.card_le_card sub).trans bound)

open Classical in
theorem parity_ok {l : List I} (nd : l.Nodup) {w : Word I}
    (hw : ∀ j ∈ l.toFinset, w j ≠ none) (a : Bool) :
    (parityWire l a).model.stable w (need a (parity l.toFinset (raw w))) := by
  change (pick (twins l) a).model.stable w _
  induction l generalizing a with
  | nil => simp [pick,twins,con,parity,E.stable,need]; cases a <;> rfl
  | cons i l ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    rw [List.toFinset_cons] at hw ⊢
    rw [twin_model,parity_insert _ (by simpa using ne : i ∉ l.toFinset)]
    apply xor_step_correct
    · exact raw_some (hw i (Finset.mem_insert_self _ _))
    · exact fun b => ih nd (fun j hj => hw j (Finset.mem_insert_of_mem hj)) b

open Emit

def nodeAt (l : List (Circuit I)) (i : ℕ) := l[i]?.getD (.con false)
def buildOp (l : List (Circuit I)) : Op I → Circuit I
  | .con b => .con b
  | .inp i => .inp i
  | .neg p => .neg (nodeAt l p)
  | .gate b p q => .gate b (nodeAt l p) (nodeAt l q)

def graph : List (Op I) → List (Circuit I)
  | [] => []
  | op :: t =>
    let l := graph t
    buildOp l op :: l

def source (src : List (Op I)) := nodeAt (graph src) 0

def readPair (l : List (Wire I × Wire I)) (i : ℕ) (a : Bool) : Wire I :=
  match l[i]? with
  | none => con (need a false)
  | some z => ref (pick z a)

def install (f : I → Bool → Wire I) (l : List (Wire I × Wire I)) (a : Bool) :
    Op I → Wire I
  | .con b => con (need a b)
  | .inp i => f i a
  | .neg p => readPair l p (!a)
  | .gate b p q => gate (need a b) (readPair l p a) (readPair l q a)

/-- Sweep over source instructions once, installing both polarities.
The two outputs are computed eagerly and added to the earlier table. -/
def load (f : I → Bool → Wire I) : List (Op I) → List (Wire I × Wire I) × ℕ
  | [] => ([],0)
  | op :: src =>
    let l := load f src
    let x := install f l.1 false op
    let y := install f l.1 true op
    ((x,y)::l.1,l.2+x.cost+y.cost)

def copy (src : List (Op I)) (f : I → Bool → Wire I) : Wire I :=
  let l := load f src
  {readPair l.1 0 true with cost := l.2+1}

theorem read_cost (l : List (Wire I × Wire I)) (n : ℕ) (a : Bool) :
    (readPair l n a).cost ≤ 1 := by
  unfold readPair
  split
  · exact le_rfl
  · exact Nat.zero_le _

theorem install_cost {f : I → Bool → Wire I} {m : ℕ} (hm : 3 ≤ m)
    (bound : ∀ i a, (f i a).cost ≤ m)
    (l : List (Wire I × Wire I)) (a) (op : Op I) : (install f l a op).cost ≤ m := by
  cases op with
  | con => exact le_trans (by decide : 1 ≤ 3) hm
  | inp => exact bound _ _
  | neg => exact (read_cost _ _ _).trans (by omega)
  | gate _ p q =>
    exact le_trans (Nat.add_le_add_right
      (Nat.add_le_add (read_cost l p a) (read_cost l q a)) 1) hm

theorem copy_cost {f : I → Bool → Wire I} {m : ℕ} (hm : 3 ≤ m)
    (bound : ∀ i a, (f i a).cost ≤ m) (src : List (Op I)) :
    (copy src f).cost ≤ 2*src.length*m+1 := by
  suffices (load f src).2 ≤ 2*src.length*m from Nat.add_le_add_right this _
  induction src with
  | nil => exact Nat.zero_le _
  | cons op t ih =>
    rw [load,List.length_cons,Nat.mul_succ,add_mul]
    have := install_cost hm bound (load f t).1 true op
    have := install_cost hm bound (load f t).1 false op
    dsimp only
    omega

theorem load_model (src : List (Op I)) (f : I → Bool → Wire I) (i : ℕ) (a : Bool) :
    (readPair (load f src).1 i a).model =
      ((nodeAt (graph src) i).nnf a).subst (fun i a => (f i a).model) := by
  induction src generalizing i a with
  | nil => rfl
  | cons op t ih =>
    cases i with
    | succ i => exact ih i a
    | zero =>
      have here : (readPair (load f (op::t)).1 0 a).model =
          (install f (load f t).1 a op).model := by cases a <;> rfl
      rw [here]
      change _ = ((buildOp (graph t) op).nnf a).subst _
      cases op with
      | con | inp => rfl
      | neg p => exact ih p (!a)
      | gate b p q =>
        exact congrArg₂ (E.gate (need a b)) (ih p a) (ih q a)

theorem copy_model (src : List (Op I)) (f : I → Bool → Wire I) :
    (copy src f).model = ((source src).nnf true).subst (fun i a => (f i a).model) :=
  load_model src f 0 true

theorem copy_ok {src : List (Op I)} {f : I → Bool → Wire I} {w : Word I}
    {v : Bool} (x : I → Bool) (out : ((source src).nnf true).eval x = v)
    (good : ∀ i a, x i = need a v → (f i a).model.stable w v) :
    (copy src f).model.stable w v := by
  rw [copy_model]
  exact E.subst_stable _ _ _ _ _ good out

open Classical in
theorem source_size (src : List (Op I)) : (source src).size ≤ src.length+1 := by
  have inv (src : List (Op I)) :
      (graph src).length = src.length ∧ ∀ i, ∀ e ∈ (nodeAt (graph src) i).nodes,
        e = .con false ∨ e ∈ graph src := by
    induction src with
    | nil =>
      refine ⟨rfl,?_⟩
      intro i e he
      simp only [graph,nodeAt,List.getElem?_nil,Option.getD_none,Circuit.nodes,
        Finset.mem_singleton] at he
      exact Or.inl he
    | cons op t ih =>
      rw [graph]
      refine ⟨congrArg Nat.succ ih.1,?_⟩
      intro i e he
      have up (j : ℕ) (hj : e ∈ (nodeAt (graph t) j).nodes) :
          e = .con false ∨ e ∈ buildOp (graph t) op :: graph t :=
        (ih.2 _ _ hj).imp_right (List.mem_cons_of_mem _)
      cases i with
      | succ i => exact up i he
      | zero =>
        change e ∈ (buildOp (graph t) op).nodes at he
        by_cases eq : e = buildOp (graph t) op
        · exact Or.inr (List.mem_cons.mpr (Or.inl eq))
        cases op with
        | con | inp => exact (eq (Finset.mem_singleton.mp he)).elim
        | neg p => exact up p ((Finset.mem_insert.mp he).resolve_left eq)
        | gate _ p q =>
          rcases Finset.mem_union.mp ((Finset.mem_insert.mp he).resolve_left eq) with h|h
          · exact up p h
          · exact up q h
  have sub : (source src).nodes ⊆ insert (.con false) (graph src).toFinset := by
    intro x h
    exact Finset.mem_insert.mpr (((inv src).2 0 x h).imp_right List.mem_toFinset.mpr)
  exact (Finset.card_le_card sub).trans ((Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right ((List.toFinset_card_le _).trans (inv src).1.le) _))

theorem copy_extra {f : I → Bool → Wire I} {B : Finset (E I)} {m : ℕ}
    (hm : 1 ≤ m) (h : ∀ i a, (f i a).model.extra B ≤ m) (src : List (Op I)) :
    (copy src f).model.extra B ≤ 2*(src.length+1)*m := by
  rw [copy_model]
  apply (E.subst_cost _ _ hm h).trans
  exact Nat.mul_le_mul_right _
    (((source src).nnf_size true).trans (Nat.mul_le_mul_left _ (source_size src)))

#print axioms parity_ok
#print axioms copy_ok
#print axioms copy_extra

end Hazard.Build
