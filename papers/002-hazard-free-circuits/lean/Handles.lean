import Result

/-!
Direct assembly of a DAG. An address is the length of the list at the
time a node was allocated. Prepending instructions preserves all earlier
addresses. Only the instruction being written needs backward distances.
The implementation never asks two circuits whether they are equal.
-/
namespace Hazard.Build.Direct
open Emit
variable {I J : Type}
abbrev Mem (I : Type) := List (Op I)
abbrev Gen (I : Type) := Mem I → Mem I × ℕ
variable {s t u : Mem I} {x y : Wire I} {f g : Gen I} {m n i : ℕ}

def dist (s : Mem I) (i : ℕ) := s.length - (i+1)

def Has (s : Mem I) (i : ℕ) (c : Circuit I) :=
  i < s.length ∧ nodeAt (graph s) (dist s i) = c

def Keeps (s t : Mem I) := ∀ i c, Has s i c → Has t i c

theorem keep (s : Mem I) : Keeps s s := fun _ _ h => h
theorem Keeps.trans (h : Keeps s t) (k : Keeps t u) : Keeps s u :=
  fun i c e => k i c (h i c e)

theorem prepend (op : Op I) (s : Mem I) : Keeps s (op::s) := by
  intro i c h
  obtain ⟨hl,he⟩ := h
  have hd : dist (op::s) i = dist s i + 1 := by
    simp only [dist,List.length_cons]
    omega
  refine ⟨Nat.lt_succ_of_lt hl,?_⟩
  rw [hd,graph]
  simpa only [nodeAt,List.getElem?_cons_succ] using he

theorem fresh (op : Op I) (s : Mem I) :
    Has (op::s) s.length (buildOp (graph s) op) := by
  refine ⟨Nat.lt_succ_self _,?_⟩
  rw [show dist (op::s) s.length = 0 by simp [dist]]
  rfl

structure Grows (s t : Mem I) (m : ℕ) : Prop where
  ok : valid t
  saves : Keeps s t
  bound : t.length ≤ s.length + 2*m

theorem still (hs : valid s) : Grows s s 0 := ⟨hs,keep s,by simp⟩

theorem Grows.thenDo (h : Grows s t m) (k : Grows t u n) : Grows s u (m+n) :=
  ⟨k.ok,h.saves.trans k.saves,by have := h.bound; have := k.bound; omega⟩

theorem Grows.le (h : Grows s t m) (e : m ≤ n) : Grows s t n :=
  ⟨h.ok,h.saves,by have := h.bound; omega⟩

theorem Grows.push (h : Grows s t m) {op : Op I} (r : op.readyAt t.length) :
    Grows s (op::t) (m+1) :=
  ⟨⟨r,h.ok⟩,h.saves.trans (prepend _ _),by rw [List.length_cons]; have := h.bound; omega⟩

/-- All input addresses continue to work if earlier code has grown. -/
def Makes (s : Mem I) (f : Gen I) (x : Wire I) : Prop :=
  ∀ t, valid t → Keeps s t → Grows t (f t).1 x.cost ∧ Has (f t).1 (f t).2 x.net

theorem Makes.later (h : Makes s f x) (e : Keeps s t) : Makes t f x :=
  fun _ ok k => h _ ok (e.trans k)

def use (i : ℕ) : Gen I := fun s => (s,i)
def constant (b : Bool) : Gen I := fun s => (.con b :: s,s.length)
def input (i : I) (a : Bool) : Gen I := fun s =>
  if a then (.inp i :: s,s.length) else (.neg 0 :: .inp i :: s,s.length+1)

theorem use_ok (h : Has s i x.net) : Makes s (use i) (ref x) :=
  fun _ ok k => ⟨still ok,k _ _ h⟩

theorem constant_ok (b : Bool) : Makes s (constant b) (con b) :=
  fun t ok _ => ⟨(still ok).push (op:=.con b) trivial,fresh (.con b) t⟩

theorem input_ok (i : I) (a : Bool) : Makes s (input i a) (lit i a) := by
  intro t ok _
  cases a with
  | true => exact ⟨(still ok).push (op:=.inp i) trivial,fresh (.inp i) t⟩
  | false =>
    let l := Op.inp i :: t
    have le : valid l := ⟨trivial,ok⟩
    exact ⟨⟨⟨Nat.succ_pos _,le⟩,(prepend (.inp i) t).trans (prepend (.neg 0) l),
      by simp [input,lit,Nat.add_assoc]⟩,fresh (.neg 0) l⟩

def binary (b : Bool) (f g : Gen I) : Gen I := fun s =>
  let a := f s
  let z := g a.1
  let t := z.1
  (.gate b (dist t a.2) (dist t z.2) :: t,t.length)

theorem binary_ok (b : Bool) (hf : Makes s f x) (hg : Makes s g y) :
    Makes s (binary b f g) (gate b x y) := by
  intro t ok k
  obtain ⟨a,ha⟩ := hf t ok k
  obtain ⟨z,hz⟩ := hg _ a.ok (k.trans a.saves)
  let r := (g (f t).1).1
  let i := (f t).2
  let j := (g (f t).1).2
  let op : Op I := .gate b (dist r i) (dist r j)
  have hi : Has r i x.net := z.saves _ _ ha
  have hj : Has r j y.net := hz
  have ready : op.readyAt r.length := by
    change dist r i < r.length ∧ dist r j < r.length
    have := hi.1
    unfold dist
    omega
  refine ⟨(a.thenDo z).push ready,?_⟩
  have e : buildOp (graph r) op = (gate b x y).net := by
    change Circuit.gate b (nodeAt (graph r) (dist r i)) (nodeAt (graph r) (dist r j)) = _
    rw [hi.2,hj.2]
    rfl
  change Has (op::r) r.length (gate b x y).net
  rw [← e]
  exact fresh op r

def many (b : Bool) (f : J → Gen I) : List J → Gen I
  | [] => constant (!b)
  | j :: l => binary b (f j) (many b f l)

def both (l : List J) (f : J → J → Gen I) :=
  many true (fun j => many false (f j) l) l

theorem many_ok {f : J → Gen I} {F : J → Wire I} (b : Bool) (l : List J)
    (h : ∀ j, Makes s (f j) (F j)) : Makes s (many b f l) (join b F l) := by
  induction l with
  | nil => exact constant_ok _
  | cons j l ih => exact binary_ok _ (h j) ih

theorem both_ok {f : J → J → Gen I} {F : J → J → Wire I} (l : List J)
    (h : ∀ i j, Makes s (f i j) (F i j)) : Makes s (both l f) (duel l F) :=
  many_ok _ _ fun i => many_ok _ _ (h i)

abbrev Ids := ℕ × ℕ
abbrev Wires (I : Type) := Wire I × Wire I

def sel (a : Ids) (p : Bool) := if p then a.2 else a.1

def Stored (t : Mem I) (a : Ids) (z : Wires I) :=
  ∀ p, Has t (sel a p) (pick z p).net

def runPair (f : Bool → Gen I) (s : Mem I) : Mem I × Ids :=
  let a := f false s
  let b := f true a.1
  (b.1,a.2,b.2)

theorem runPair_ok {f : Bool → Gen I} {w : Bool → Wire I} (hs : valid s)
    (h : ∀ a, Makes s (f a) (w a)) :
    let out := runPair f s
    Grows s out.1 ((w false).cost+(w true).cost) ∧ Stored out.1 out.2 (w false,w true) := by
  obtain ⟨a,ha⟩ := h false s hs (keep _)
  obtain ⟨z,hz⟩ := h true _ a.ok a.saves
  refine ⟨a.thenDo z,fun p => ?_⟩
  cases p
  · exact z.saves _ _ ha
  · exact hz

def bitStep (i : I) (a : Ids) (b : Bool) : Gen I :=
  binary true (binary false (input i true) (use (sel a (!b))))
    (binary false (input i false) (use (sel a b)))

theorem bitStep_ok (i : I) {a : Ids} {z : Wires I} (h : Stored s a z) (b : Bool) :
    Makes s (bitStep i a b) (xorWire i (pick z) b) :=
  binary_ok _ (binary_ok _ (input_ok i true) (use_ok (x:=pick z (!b)) (h _)))
    (binary_ok _ (input_ok i false) (use_ok (x:=pick z b) (h _)))

def pairParity : List I → Mem I → Mem I × Ids
  | [], s => runPair (fun a => constant (!a)) s
  | i::l, s =>
    let z := pairParity l s
    runPair (bitStep i z.2) z.1

theorem pairParity_ok (l : List I) (hs : valid s) :
    Grows s (pairParity l s).1 (10*l.length+2) ∧
    Stored (pairParity l s).1 (pairParity l s).2 (twins l) := by
  induction l with
  | nil => exact runPair_ok (w:=fun a => con (!a)) hs (fun a => constant_ok _)
  | cons i l ih =>
    obtain ⟨z,hz⟩ := ih
    obtain ⟨p,hp⟩ := runPair_ok z.ok (bitStep_ok i hz)
    refine ⟨(z.thenDo p).le ?_,hp⟩
    simp [xorWire,gate,lit,ref]
    omega

def parity (l : List I) (a : Bool) : Gen I := fun s =>
  let z := pairParity l s
  (z.1,sel z.2 a)

theorem parity_ok (l : List I) (a : Bool) : Makes s (parity l a) (parityWire l a) := by
  intro t ok _
  obtain ⟨h,k⟩ := pairParity_ok l ok
  exact ⟨h,k a⟩

def takeId (l : List Ids) (i : ℕ) (a : Bool) : Gen I :=
  match l[i]? with
  | none => constant (need a false)
  | some z => use (sel z a)

def Loaded (s : Mem I) (l : List Ids) (v : List (Wires I)) :=
  ∀ i : ℕ, Option.Rel (Stored s) l[i]? v[i]?

theorem take_ok {l : List Ids} {v : List (Wires I)} (h : Loaded s l v) (i : ℕ) (a : Bool) :
    Makes s (takeId l i a) (readPair v i a) := by
  unfold takeId readPair
  have hh := h i
  generalize l[i]? = u at hh ⊢
  generalize v[i]? = z at hh ⊢
  cases hh with
  | none => exact constant_ok _
  | some hx => exact use_ok (x:=pick _ a) (hx a)

def setUp (f : I → Bool → Gen I) (l : List Ids) (a : Bool) : Op I → Gen I
  | .con b => constant (need a b)
  | .inp i => f i a
  | .neg p => takeId l p (!a)
  | .gate b p q => binary (need a b) (takeId l p a) (takeId l q a)

variable {F : I → Bool → Gen I} {W : I → Bool → Wire I}

theorem setUp_ok {l : List Ids} {v : List (Wires I)} (hl : Loaded s l v)
    (hf : ∀ i a, Makes s (F i a) (W i a)) (a : Bool) (op : Op I) :
    Makes s (setUp F l a op) (install W v a op) := by
  cases op with
  | con => exact constant_ok _
  | inp => exact hf _ _
  | neg => exact take_ok hl _ _
  | gate => exact binary_ok _ (take_ok hl _ _) (take_ok hl _ _)

def populate (f : I → Bool → Gen I) : List (Op I) → Mem I → Mem I × List Ids
  | [], s => (s,[])
  | op :: src, s =>
    let v := populate f src s
    let z := runPair (fun a => setUp f v.2 a op) v.1
    (z.1,z.2::v.2)

theorem preserve {a : Option Ids} {v : Option (Wires I)} (k : Keeps s t)
    (h : Option.Rel (Stored s) a v) : Option.Rel (Stored t) a v := by
  cases h with
  | none => exact .none
  | some he => exact .some fun b => k _ _ (he b)

theorem populate_ok (src : List (Op I)) (hs : valid s)
    (hf : ∀ i a, Makes s (F i a) (W i a)) :
    let d := populate F src s
    Grows s d.1 (load W src).2 ∧ Loaded d.1 d.2 (load W src).1 := by
  induction src with
  | nil => exact ⟨still hs,fun _ => by simp [populate,load]; exact .none⟩
  | cons op src ih =>
    obtain ⟨z,hz⟩ := ih
    obtain ⟨p,hp⟩ := runPair_ok z.ok (fun a =>
      setUp_ok hz (fun i b => (hf i b).later z.saves) a op)
    simp only [populate,load]
    refine ⟨(z.thenDo p).le (Nat.add_assoc ..).ge,fun i => ?_⟩
    cases i with
    | zero => exact .some hp
    | succ i =>
      rw [List.getElem?_cons_succ,List.getElem?_cons_succ]
      exact preserve p.saves (hz i)

def replicateNet (src : List (Op I)) (f : I → Bool → Gen I) : Gen I := fun s =>
  let z := populate f src s
  takeId z.2 0 true z.1

theorem replicateNet_ok (src : List (Op I)) (hf : ∀ i a, Makes s (F i a) (W i a)) :
    Makes s (replicateNet src F) (copy src W) := by
  intro t ok k
  obtain ⟨h,y⟩ := populate_ok src ok (fun i a => (hf i a).later k)
  obtain ⟨z,hz⟩ := take_ok y 0 true _ h.ok (keep _)
  exact ⟨h.thenDo (z.le (read_cost _ _ _)),hz⟩

#print axioms parity_ok
#print axioms replicateNet_ok

end Hazard.Build.Direct
