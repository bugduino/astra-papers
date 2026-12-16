import HashOutput

/-! A writer with explicit address arithmetic. The store is a reversed
instruction list. Handle i is measured from the beginning of emission.
Compute the backward distance by skipping i+1 cells and counting the rest. -/
namespace Hazard.Build.Costed.Alloc
open Direct Emit BinaryField.Scan
variable {I A B : Type}

def extent : List A → Job ℕ
  | [] => ⟨0,1⟩
  | _::s => one Nat.succ (extent s)

theorem extent_ok (s : List A) : (extent s).out = s.length ∧ (extent s).cost = s.length+1 := by
  induction s with
  | nil => exact ⟨rfl,rfl⟩
  | cons _ s ih => simp only [extent,one,ih.1,ih.2,List.length_cons, and_self]

def discard : List A → ℕ → Job (List A)
  | [],_ => ⟨[],1⟩
  | a::s,0 => ⟨a::s,1⟩
  | _::s,i+1 => one id (discard s i)

theorem discard_ok (s : List A) (i : ℕ) :
    (discard s i).out = s.drop i ∧ (discard s i).cost ≤ s.length+1 := by
  induction s generalizing i with
  | nil => simp [discard]
  | cons a s ih =>
    cases i with
    | zero => simp [discard]
    | succ i =>
      simp only [discard,one,id_eq,List.drop_succ_cons,List.length_cons]
      exact ⟨(ih i).1,Nat.succ_le_succ (ih i).2⟩

def offset (s : Mem I) (i : ℕ) :=
  let v := discard s (i+1)
  let r := extent v.out
  Job.mk r.out (v.cost+r.cost+1)

theorem offset_ok (s : Mem I) (i : ℕ) :
    (offset s i).out = dist s i ∧ (offset s i).cost ≤ 2*s.length+3 := by
  obtain ⟨eq,h⟩ := discard_ok s (i+1)
  simp only [offset,eq,(extent_ok _).1,(extent_ok _).2,List.length_drop,dist]
  exact ⟨trivial,by omega⟩

abbrev Writer (I A : Type) := Mem I → Job (Mem I × A)
abbrev Plain (I A : Type) := Mem I → Mem I × A

def credit (s : Mem I) := 10*s.length^2

def Spec (f : Writer I A) (g : Plain I A) : Prop :=
  ∀ s, (f s).out = g s ∧ (f s).cost + credit s ≤ credit (g s).1

def done (x : A) : Writer I A := fun s => ⟨(s,x),0⟩

def thenDo (f : Writer I A) (g : A → Writer I B) : Writer I B := fun s =>
  let a := f s
  let b := g a.out.2 a.out.1
  ⟨b.out,a.cost+b.cost⟩

theorem done_ok (x : A) : Spec (I:=I) (done x) (fun s => (s,x)) :=
  fun _ => ⟨rfl,(Nat.zero_add _).le⟩

theorem Spec.seq {f : Writer I A} {g : Plain I A} {u : A → Writer I B} {v : A → Plain I B}
    (h : Spec f g) (k : ∀ a, Spec (u a) (v a)) :
    Spec (thenDo f u) (fun s => v (g s).2 (g s).1) := by
  intro s
  obtain ⟨e,l⟩ := h s
  obtain ⟨d,r⟩ := k (g s).2 (g s).1
  simp only [thenDo,e,d]
  exact ⟨trivial,by omega⟩

def put (op : Op I) : Writer I ℕ := fun s =>
  let t := extent s
  ⟨(op :: s,t.out),t.cost+1⟩

theorem put_ok (op : Op I) : Spec (put op) (fun s => (op :: s,s.length)) := by
  intro s
  simp only [put,(extent_ok _).1,(extent_ok _).2,credit,List.length_cons,Prod.mk.injEq,
    true_and]
  nlinarith

def link (b : Bool) (x y : ℕ) : Writer I ℕ := fun s =>
  let l := offset s x
  let r := offset s y
  let t := put (.gate b l.out r.out) s
  ⟨t.out,l.cost+r.cost+t.cost⟩

theorem link_ok (b : Bool) (x y : ℕ) :
    Spec (I:=I) (link b x y) (fun s => (.gate b (dist s x) (dist s y) :: s,s.length)) := by
  intro s
  obtain ⟨e,h⟩ := offset_ok s x
  obtain ⟨f,k⟩ := offset_ok s y
  simp only [link,put,e,f,(extent_ok _).1,(extent_ok _).2,credit,List.length_cons,true_and]
  nlinarith

def literal (i : I) (a : Bool) : Writer I ℕ :=
  if a then put (.inp i) else thenDo (put (.inp i)) (fun _ => put (.neg 0))

theorem literal_ok (i : I) (a : Bool) : Spec (literal i a) (input i a) := by
  cases a
  · exact (put_ok (.inp i)).seq (fun _ => put_ok (.neg 0))
  · exact put_ok (.inp i)

def bothSides (b : Bool) (f g : Writer I ℕ) :=
  thenDo f fun x => thenDo g fun y => link b x y

theorem combine_ok {f g : Writer I ℕ} {u v : Gen I}
    (b : Bool) (h : Spec f u) (k : Spec g v) :
    Spec (bothSides b f g) (binary b u v) :=
  h.seq fun x => k.seq fun y => link_ok b x y

def chain (b : Bool) (f : A → Writer I ℕ) : List A → Writer I ℕ
  | [] => put (.con (!b))
  | x :: xs => bothSides b (f x) (chain b f xs)

theorem chain_ok (b : Bool) {f : A → Writer I ℕ} {g : A → Gen I}
    (h : ∀ a, Spec (f a) (g a)) (xs : List A) : Spec (chain b f xs) (many b g xs) := by
  induction xs with
  | nil => exact put_ok (.con (!b))
  | cons x xs ih => exact combine_ok _ (h x) ih

def grid (xs : List A) (f : A → A → Writer I ℕ) :=
  chain true (fun i => chain false (f i) xs) xs

theorem grid_ok (xs : List A) {f : A → A → Writer I ℕ} {g : A → A → Gen I}
    (h : ∀ a b, Spec (f a b) (g a b)) : Spec (grid xs f) (both xs g) :=
  chain_ok _ (fun i => chain_ok _ (h i) _) _

end Hazard.Build.Costed.Alloc
