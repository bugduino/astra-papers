import Uniform

/-! Address zero is empty. A positive address points to two smaller
addresses in an append-only heap. The tree in the specification is
never an operand of the address interpreter. -/
namespace Hazard.Machine
open Cell

abbrev Heap := List (ℕ × ℕ)

inductive Reads (h : Heap) : ℕ → Cell → Prop where
  | nil : Reads h 0 nil
  | pair {i l r : ℕ} {a b : Cell} (atCell : h[i]? = some (l,r))
      (lo : l ≤ i) (hi : r ≤ i) (left : Reads h l a) (right : Reads h r b) :
      Reads h (i+1) (Cell.pair a b)

namespace Reads
variable {h g : Heap} {p : ℕ} {x : Cell}

theorem bound (u : Reads h p x) : p ≤ h.length := by
  cases u with
  | nil => exact Nat.zero_le _
  | pair atCell _ _ _ _ => exact List.getElem?_eq_some_iff.mp atCell |>.choose

theorem later (u : Reads h p x) (le : h <+: g) : Reads g p x := by
  induction u with
  | nil => exact .nil
  | @pair i l r a b atCell lo hi _ _ L R =>
    obtain ⟨q,rfl⟩ := le
    exact .pair (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp atCell).choose]
                    exact atCell) lo hi L R

theorem unique {y : Cell} (u : Reads h p x) (v : Reads h p y) : x = y := by
  induction u generalizing y with
  | nil => cases v;rfl
  | pair atCell _ _ _ _ L R =>
    cases v with
    | pair eq _ _ l r =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (atCell.symm.trans eq))
      rw [L l,R r]

theorem empty (u : Reads h p x) : p = 0 ↔ x = Cell.nil := by cases u <;> simp
end Reads

def view (h : Heap) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | i+1 => (h[i]?).getD (0,0)

structure Out where
  heap : Heap
  ptr : ℕ
  time : ℕ

def Out.more (u : Out) (t : ℕ) : Out := ⟨u.heap,u.ptr,u.time+t⟩
def alloc (h : Heap) (p q : ℕ) : Out := ⟨h ++ [(p,q)],h.length+1,1⟩

structure Tracks (h : Heap) (out : Out) (c : Cell × ℕ) : Prop where
  grows : h <+: out.heap
  result : Reads out.heap out.ptr c.1
  clock : out.time = c.2
  space : out.heap.length ≤ h.length + out.time

theorem allocate {h : Heap} {p q : ℕ} {x y : Cell} (u : Reads h p x) (v : Reads h q y) :
    Tracks h (alloc h p q) (Cell.pair x y,1) := by
  have E : h <+: h ++ [(p,q)] := ⟨_,rfl⟩
  exact ⟨E,.pair (by simp [alloc]) u.bound v.bound (u.later E) (v.later E),rfl,by simp [alloc]⟩

variable {h : Heap} {p : ℕ} {x : Cell} {u v : Out} {m n : ℕ} {y : Cell}

theorem Reads.viewL (r : Reads h p x) : Reads h (view h p).1 x.left := by
  cases r with
  | nil => exact .nil
  | pair a _ _ l _ => simpa [view,a,Cell.left] using l

theorem Reads.viewR (r : Reads h p x) : Reads h (view h p).2 x.right := by
  cases r with
  | nil => exact .nil
  | pair a _ _ _ l => simpa [view,a,Cell.right] using l

theorem Tracks.chain (r : Tracks h u (x,m)) (s : Tracks u.heap v (y,n)) (k : ℕ) :
    Tracks h (v.more (u.time+k)) (y,m+n+k) := by
  refine ⟨r.grows.trans s.grows,s.result,?_,?_⟩
  · simp only [Out.more,r.clock,s.clock]
    omega
  · have := r.space
    have := s.space
    simp only [Out.more]
    omega

theorem Tracks.plus (r : Tracks h u (x,m)) (k : ℕ) :
    Tracks h (u.more k) (x,m+k) :=
  ⟨r.grows,r.result,congrArg (· + k) r.clock,
    r.space.trans (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩

abbrev Proc := Heap → ℕ → Out
def Simulates (f : Proc) (a : Action) :=
  ∀ {g : Heap} {q : ℕ} {z : Cell}, Reads g q z → Tracks g (f g q) (a z)

def visit (step : Proc) (e : ℕ) (v : Out) : ℕ → ℕ → Out
  | 0,_ => v.more 1
  | t+1,p =>
    if p = 0 then v.more 1 else
      let i := view v.heap p
      let r := visit step e v t i.2
      let a := alloc r.heap i.1 r.ptr
      let b := alloc a.heap e a.ptr
      let w := step b.heap b.ptr
      w.more (r.time+6)

def execute : Code → Proc
  | .val,h,p => ⟨h,p,1⟩
  | .empty,h,_ => ⟨h,0,1⟩
  | .fst a,h,p =>
    let r := execute a h p
    ⟨r.heap,(view r.heap r.ptr).1,r.time+1⟩
  | .snd a,h,p =>
    let r := execute a h p
    ⟨r.heap,(view r.heap r.ptr).2,r.time+1⟩
  | .cons a b,h,p =>
    let r := execute a h p
    let s := execute b r.heap p
    (alloc s.heap r.ptr s.ptr).more (r.time+s.time)
  | .seq a b,h,p =>
    let r := execute a h p
    (execute b r.heap r.ptr).more (r.time+1)
  | .test d a b,h,p =>
    let r := execute d h p
    (if r.ptr = 0 then execute b r.heap p else execute a r.heap p).more (r.time+1)
  | .fold a b c,h,p =>
    let r := execute a h p
    let s := execute b r.heap p
    (visit (execute c) p s r.ptr r.ptr).more (r.time+1)

end Hazard.Machine
