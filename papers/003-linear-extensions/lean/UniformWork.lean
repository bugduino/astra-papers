import Uniform

/-!
A uniform counted implementation of the verifier. Each primitive step
is an operation on a Boolean or an index, a list cell, or a bit probe.
Both nested universal tests and the existential test are traversed in
full, even when an early exit is possible. Input-word reads walk the
list from its head. We charge a full witness scan for each requested
witness bit. The proof includes all recorded costs in a fixed polynomial.
-/
namespace Study003.Uniform
open MatrixTest Gates Tape Representation

structure Run where
  value : Bool
  cost : ℕ

namespace Run

def seek : List Bool → ℕ → Run
  | [],_ => ⟨false,1⟩
  | x :: _,0 => ⟨x,1⟩
  | _ :: xs,i+1 =>
    let t := seek xs i
    ⟨t.value,t.cost + 1⟩

theorem seek_eq (xs : List Bool) (i : ℕ) :
    (seek xs i).value = xs[i]?.getD false ∧ (seek xs i).cost ≤ xs.length + 1 := by
  induction xs generalizing i with
  | nil => simp [seek]
  | cons a xs ih =>
    cases i with
    | zero => simp [seek]
    | succ i =>
      simp only [seek,List.getElem?_cons_succ,List.length_cons]
      exact ⟨(ih i).1,Nat.succ_le_succ (ih i).2⟩

variable {α : Type}

def every (p : α → Run) : List α → Run
  | [] => ⟨true,1⟩
  | x :: xs =>
    let t := p x
    let u := every p xs
    ⟨t.value && u.value,t.cost + u.cost + 1⟩

def someBit (p : α → Run) : List α → Run
  | [] => ⟨false,1⟩
  | x :: xs =>
    let t := p x
    let u := someBit p xs
    ⟨t.value || u.value,t.cost + u.cost + 1⟩

def loop (n b : ℕ) := 1 + n*(b+1)

theorem every_eq (p : α → Run) (xs : List α) :
    (every p xs).value = xs.all (fun a => (p a).value) := by
  induction xs <;> simp [every, *]

theorem some_eq (p : α → Run) (xs : List α) :
    (someBit p xs).value = xs.any (fun a => (p a).value) := by
  induction xs <;> simp [someBit, *]

theorem every_bound (p : α → Run) (xs : List α) (b : ℕ) (h : ∀ a, (p a).cost ≤ b) :
    (every p xs).cost ≤ loop xs.length b := by
  unfold loop
  induction xs with
  | nil => simp [every]
  | cons x xs ih =>
    rw [every,List.length_cons,Nat.succ_mul]
    specialize h x
    dsimp only
    omega

theorem some_bound (p : α → Run) (xs : List α) (b : ℕ) (h : ∀ a, (p a).cost ≤ b) :
    (someBit p xs).cost ≤ loop xs.length b := by
  unfold loop
  induction xs with
  | nil => simp [someBit]
  | cons x xs ih =>
    rw [someBit,List.length_cons,Nat.succ_mul]
    specialize h x
    dsimp only
    omega
end Run

open Run

variable {n l : ℕ}

/-- Access the actual unary-header, matrix and marked-vector bit positions. -/
def arc (xs : List Bool) (i j : Fin n) : Run :=
  let t := seek xs (n+1+(j.val + n*i.val))
  ⟨t.value,t.cost+5⟩

def marker (xs : List Bool) (b : Bool) (i : Fin n) : Run :=
  let t := seek xs (n+1+(n*n + (if b then n+i.val else i.val)))
  ⟨t.value,t.cost+7⟩

def earlier (xs : List Bool) (b : Bool) (i j : Fin n) : Run :=
  let u := arc xs i j
  let v := marker xs b i
  let w := marker xs (!b) j
  ⟨u.value || (v.value && w.value), u.cost+v.cost+w.cost+3⟩

def added (xs : List Bool) (b : Bool) : Fin (n+1) → Fin (n+1) → Run
  | ⟨0,_⟩,⟨j+1,h⟩ => marker xs b (⟨j,Nat.lt_of_succ_lt_succ h⟩ : Fin n)
  | ⟨i+1,g⟩,⟨j+1,h⟩ =>
    arc xs (⟨i,Nat.lt_of_succ_lt_succ g⟩ : Fin n) ⟨j,Nat.lt_of_succ_lt_succ h⟩
  | _,⟨0,_⟩ => ⟨false,1⟩

def relCost (l : ℕ) := 3*(l+1)+30

theorem earlier_eq (xs : List Bool) (b : Bool) (i j : Fin n) :
    (earlier xs b i j).value = before xs b i j ∧
    (earlier xs b i j).cost ≤ relCost xs.length := by
  have ha (i j : Fin n) : (arc xs i j).cost ≤ xs.length + 6 :=
    Nat.add_le_add_right (seek_eq xs _).2 5
  have hm (b : Bool) (i : Fin n) : (marker xs b i).cost ≤ xs.length + 8 :=
    Nat.add_le_add_right (seek_eq xs _).2 7
  constructor
  · simp only [earlier,arc,marker,before,edge,marked,(seek_eq _ _).1]
  · have := ha i j
    have := hm b i
    have := hm (!b) j
    dsimp only [earlier,relCost]
    omega

theorem added_eq (xs : List Bool) (b : Bool) (i j : Fin (n+1)) :
    (added xs b i j).value = below xs b i j ∧
    (added xs b i j).cost ≤ relCost xs.length := by
  have ha (i j : Fin n) : (arc xs i j).value = edge xs i j ∧
      (arc xs i j).cost ≤ relCost xs.length :=
    ⟨(seek_eq _ _).1,(Nat.add_le_add_right (seek_eq xs _).2 5).trans (by unfold relCost; omega)⟩
  have hm (i : Fin n) : (marker xs b i).value = marked xs b i ∧
      (marker xs b i).cost ≤ relCost xs.length :=
    ⟨(seek_eq _ _).1,(Nat.add_le_add_right (seek_eq xs _).2 7).trans (by unfold relCost; omega)⟩
  obtain ⟨_|i,hi⟩ := i <;> obtain ⟨_|j,hj⟩ := j
  · exact ⟨rfl,by simp [added,relCost]⟩
  · exact hm _
  · exact ⟨rfl,by simp [added,relCost]⟩
  · exact ha _ _

def pair (R : Fin n → Fin n → Run) (w : Env l) (a b : Place n) : Run :=
  let r := R a.1 b.1
  let v := ((a.1 == b.1) == (a.2 == b.2)) && (!r.value || decide (a.2 < b.2))
  ⟨!(take n w a && take n w b) || v, r.cost + 2*(l+1)+24⟩

/-- Finite ranges and the product list are built once and shared. -/
def ranges (n l : ℕ) := 8*(n+1)*(n+1) + 2*(l+1) + 10

def matrix (R : Fin n → Fin n → Run) (w : Env l) : Run :=
  let is := List.finRange n
  let ps := cells n
  let pad := every (fun i : Fin l => ⟨decide (i.val < n*n) || !(w i), l+5⟩) (List.finRange l)
  let a := every (fun i => someBit (fun j => ⟨take n w (i,j),l+8⟩) is) is
  let b := every (fun i => every (fun j => pair R w i j) ps) ps
  ⟨pad.value && (a.value && b.value),ranges n l + pad.cost + a.cost + b.cost⟩

theorem matrix_eq (R : Fin n → Fin n → Run) (w : Env l) :
    (matrix R w).value = accept (fun i j => (R i j).value) w := by
  simp only [matrix,every_eq,some_eq,accept,check,clean,validPair,pair]

def matrixCost (n l k : ℕ) :=
  ranges n l + loop l (l+5) + loop n (loop n (l+8)) +
    loop (n*n) (loop (n*n) (k + 2*(l+1)+24))

theorem matrix_bound (R : Fin n → Fin n → Run) (w : Env l)
    (k : ℕ) (h : ∀ i j, (R i j).cost ≤ k) :
    (matrix R w).cost ≤ matrixCost n l k := by
  dsimp only [matrix,matrixCost]
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl ?_) ?_) ?_
  · simpa only [List.length_finRange] using every_bound _ (List.finRange l) (l+5)
      (fun _ => le_rfl)
  · apply (every_bound _ _ (loop n (l+8)) ?_).trans
    · rw [List.length_finRange]
    · intro i
      apply (some_bound _ _ (l+8) (fun _ => le_rfl)).trans
      rw [List.length_finRange]
  · apply (every_bound _ _ (loop (n*n) (k + 2*(l+1)+24)) ?_).trans
    · rw [cells_len]
    · intro i
      apply (every_bound _ _ (k + 2*(l+1)+24) ?_).trans
      · rw [cells_len]
      · intro j
        exact Nat.add_le_add_right (Nat.add_le_add_right (h i.1 j.1) _) _

#print axioms matrix
#print axioms matrix_bound
theorem loop_mono {a b c d : ℕ} (h : a ≤ b) (g : c ≤ d) : loop a c ≤ loop b d :=
  Nat.add_le_add_left (Nat.mul_le_mul h (Nat.succ_le_succ g)) _

theorem matrix_mono {m k : ℕ} (h : n ≤ m) : matrixCost n l k ≤ matrixCost m l k := by
  have g : n*n ≤ m*m := Nat.mul_le_mul h h
  have p := Nat.succ_le_succ h
  have r : ranges n l ≤ ranges m l :=
    Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul (Nat.mul_le_mul_left 8 p) p) _) _
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right r _)
    (loop_mono h (loop_mono h le_rfl))) (loop_mono g (loop_mono g le_rfl))

def run (xs : List Bool) (t : Test) (b : Bool) (w : Env (width xs.length)) : Run :=
  let n := orderSize xs
  let a := match t with
    | .leaf => matrix (added (n:=n) xs b) w
    | .order => matrix (earlier (n:=n) xs b) w
  ⟨a.value, 5*(xs.length+1)+a.cost⟩

theorem run_eq (xs : List Bool) (t : Test) (b : Bool) (w : Env (width xs.length)) :
    (run xs t b w).value = verify xs t b w := by
  cases t <;> simp only [run,matrix_eq,verify,(added_eq _ _ _ _).1,(earlier_eq _ _ _ _).1]

def limit (l : ℕ) := 5*(l+1) + matrixCost (l+1) (width l) (relCost l)

theorem run_bound (xs : List Bool) (t : Test) (b : Bool) (w : Env (width xs.length)) :
    (run xs t b w).cost ≤ limit xs.length := by
  have h := orderSize_le xs
  cases t
  · exact Nat.add_le_add_left
      ((matrix_bound _ _ _ (fun i j => (added_eq xs b i j).2)).trans
        (matrix_mono (Nat.succ_le_succ h))) _
  · exact Nat.add_le_add_left
      ((matrix_bound _ _ _ (fun i j => (earlier_eq xs b i j).2)).trans
        (matrix_mono (Nat.le_succ_of_le h))) _

theorem loop_poly {n k : ℕ → ℕ} (h : Poly n) (g : Poly k) :
    Poly (fun l => loop (n l) (k l)) :=
  (Poly.const 1).add (h.mul (g.add (.const 1)))

theorem limit_poly : Poly limit := by
  have n := Poly.id.add (.const 1)
  have f := n.add (.const 1)
  have k : Poly relCost := ((Poly.const 3).mul n).add (.const 30)
  have w := width_poly
  have u := (Poly.const 2).mul (w.add (.const 1))
  have p := ((((Poly.const 8).mul f).mul f).add u).add (.const 10)
  have g := ((p.add (loop_poly w (w.add (.const 5)))).add
    (loop_poly n (loop_poly n (w.add (.const 8))))).add
      (loop_poly (n.mul n) (loop_poly (n.mul n) ((k.add u).add (.const 24))))
  exact ((Poly.const 5).mul n).add g

def verified (xs : List Bool) (t : Test) (b : Bool) :=
  Fintype.card {w : Env (width xs.length) // (run xs t b w).value = true}

theorem verified_eq (xs : List Bool) (t : Test) (b : Bool) :
    verified xs t b = count xs t b := by
  apply Fintype.card_congr
  exact (Equiv.refl _).subtypeEquiv (fun w => by simp [run_eq])

/-- The two polynomials and the algorithm are common to all instances.
The count identities hold for every valid input numbering, including
the inconsistent relations whose extension sets are empty. -/
theorem uniform :
    Poly width ∧ Poly limit ∧
    (∀ xs t b w, (run xs t b w).cost ≤ limit xs.length) ∧
    ∀ {A : Type} [Fintype A] (xs : List Bool) (R : A → A → Prop) (z : Bool → A),
      Describes xs R z → ∀ b,
      verified xs .leaf b =
        Fintype.card (Orders.Ext (Orders.leaf R (z b)) (Fintype.card A + 1)) ∧
      verified xs .order b = Orders.beforeCount R (z b) (z (!b)) := by
  refine ⟨width_poly,limit_poly,run_bound,?_⟩
  intro A _ xs R z h b
  rw [verified_eq,verified_eq]
  exact counts h b

#print axioms run
#print axioms uniform
end Study003.Uniform
