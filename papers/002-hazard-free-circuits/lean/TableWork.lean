import ResolverBound

/-! Tables are lists of records. A function over finite keys is
represented by a default and a list of updates in search order.
Inserting an update shares the previous list. -/
namespace Hazard.Build.Costed
open BinaryField.Scan
variable {A B C : Type}

def collect (f : A → Job B) : List A → Job (List B)
  | [] => ⟨[],1⟩
  | x :: xs =>
    let a := f x
    let b := collect f xs
    ⟨a.out :: b.out,a.cost+b.cost+3⟩

def select (p : A → Job Bool) : List A → Job (List A)
  | [] => ⟨[],1⟩
  | x :: xs =>
    let a := p x
    let b := select p xs
    ⟨if a.out then x :: b.out else b.out,a.cost+b.cost+3⟩

theorem collect_eq (f : A → Job B) (xs : List A) :
    (collect f xs).out = xs.map (fun x => (f x).out) := by
  induction xs <;> simp [collect, *]

theorem select_eq (p : A → Job Bool) (xs : List A) :
    (select p xs).out = xs.filter (fun x => (p x).out) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [select,List.filter,ih]; cases (p i).out <;> rfl

theorem collect_le (f : A → Job B) (xs : List A) (c : ℕ)
    (h : ∀ i ∈ xs, (f i).cost ≤ c) :
    (collect f xs).cost ≤ loop xs.length c := by
  induction xs with
  | nil => simp [collect,loop]
  | cons i xs ih =>
    specialize ih fun x hx => h _ (List.mem_cons_of_mem _ hx)
    have := h i List.mem_cons_self
    simp only [collect,loop,List.length_cons,Nat.succ_mul] at *
    omega

theorem select_le (p : A → Job Bool) (xs : List A) (c : ℕ)
    (h : ∀ i ∈ xs, (p i).cost ≤ c) :
    (select p xs).cost ≤ loop xs.length c := by
  induction xs with
  | nil => simp [select,loop]
  | cons i xs ih =>
    specialize ih fun x hx => h _ (List.mem_cons_of_mem _ hx)
    have := h i List.mem_cons_self
    simp only [select,loop,List.length_cons,Nat.succ_mul] at *
    omega

theorem loop_le {x y a b : ℕ} (h : x ≤ y) (l : a ≤ b) :
    loop x a ≤ loop y b :=
  Nat.add_le_add_right (Nat.mul_le_mul h (Nat.add_le_add_right l _)) _

def pairUp (xs : List A) (ys : List B) (f : A → B → Job C) :=
  let v := collect (fun z : A × B => f z.1 z.2) (xs ×ˢ ys)
  Job.mk v.out (v.cost + loop xs.length (loop ys.length 3))

theorem pair_eq (xs : List A) (ys : List B) (f : A → B → Job C) :
    (pairUp xs ys f).out = (xs ×ˢ ys).map (fun z => (f z.1 z.2).out) := by
  simp only [pairUp,collect_eq]

def pairTime (x y c : ℕ) := loop (x*y) c + loop x (loop y 3)

theorem pair_le (xs : List A) (ys : List B) (f : A → B → Job C) (c : ℕ)
    (h : ∀ x ∈ xs, ∀ y ∈ ys, (f x y).cost ≤ c) :
    (pairUp xs ys f).cost ≤ pairTime xs.length ys.length c := by
  unfold pairTime pairUp
  apply Nat.add_le_add_right
  rw [← List.length_product]
  apply collect_le
  intro z hz
  obtain ⟨a,b⟩ := List.mem_product.mp hz
  exact h _ a _ b

def vectors [DecidableEq A] (vs : List B) (zero : B) : List A → Job (List (A → B))
  | [] => ⟨[fun _ => zero],2⟩
  | x :: xs =>
    let t := vectors vs zero xs
    let a := pairUp vs t.out (fun v f => ⟨Function.update f x v,2⟩)
    ⟨a.out,t.cost+a.cost+2⟩

theorem vectors_eq [DecidableEq A] (vs : List B) (zero : B) (xs : List A) :
    (vectors vs zero xs).out = functions vs zero xs := by
  induction xs <;> simp only [vectors,functions,pair_eq, *]

theorem pair_mono {x y a b c d : ℕ} (h : x ≤ a) (l : y ≤ b) (p : c ≤ d) :
    pairTime x y c ≤ pairTime a b d :=
  Nat.add_le_add (loop_le (Nat.mul_le_mul h l) p) (loop_le h (loop_le l le_rfl))

def vecTime (n q t : ℕ) := n*(pairTime q t 2+2)+2

theorem vectors_le [DecidableEq A] (vs : List B) (zero : B) (xs : List A) (n q t : ℕ)
    (len : xs.length ≤ n) (size : vs.length ≤ q) (pos : 0 < q) (all : q^n ≤ t) :
    (vectors vs zero xs).cost ≤ vecTime n q t := by
  suffices H : (vectors vs zero xs).cost ≤ vecTime xs.length q t from
    H.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ len) _)
  induction xs with
  | nil => simp [vectors,vecTime]
  | cons x xs ih =>
    rw [List.length_cons] at len
    specialize ih (by omega)
    have h : (vectors vs zero xs).out.length ≤ t := by
      rw [vectors_eq,functions_length]
      exact ((Nat.pow_le_pow_left size _).trans (Nat.pow_le_pow_right pos (by omega))).trans all
    rw [vectors]
    have hc := (pair_le vs (vectors vs zero xs).out
      (fun v f => ⟨Function.update f x v,2⟩) 2 (by intros; exact le_rfl)).trans
        (pair_mono size h le_rfl)
    simp only [vecTime,List.length_cons,Nat.succ_mul] at *
    omega

end Hazard.Build.Costed
