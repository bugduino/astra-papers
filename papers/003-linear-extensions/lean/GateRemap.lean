import GatePrograms

/-! Embedding a circuit changes references to its input wires.
Earlier outputs within the same circuit retain their relative indices. -/
namespace Study003.Stacks.Layout.Gate
open Gates Compiler Fast
variable {n m k : ℕ}

theorem ops_join (p : Circuit n m) (q : Circuit m k) :
    ops (join p q) = ops p ++ ops q := by
  induction p with
  | done => rfl
  | step g c ih => rw [join,ops,ih,ops,List.cons_append]

def liftAt (r : ℕ → ℕ) (b i : ℕ) := if i < b then i else r (i-b)+b

def adjust (r : ℕ → ℕ) (b : ℕ) (u : Code) : Code :=
  if u.1 = 0 then u else
  (u.1,u.2.1,liftAt r b u.2.2.1,if u.1 = 1 then 0 else liftAt r b u.2.2.2)

def remap (r : ℕ → ℕ) (b : ℕ) : List Code → List Code
  | [] => []
  | u::us => adjust r b u :: remap r (b+1) us

theorem remap_len (r : ℕ → ℕ) (b : ℕ) (us : List Code) :
    (remap r b us).length = us.length := by
  induction us generalizing b with
  | nil => rfl
  | cons u us ih => simp [remap,ih]

theorem remap_get (r : ℕ → ℕ) (b : ℕ) (us : List Code) (i : ℕ) :
    (remap r b us)[i]?.getD blank = adjust r (b+i) (us[i]?.getD blank) := by
  induction us generalizing b i with
  | nil => simp [remap,adjust,blank]
  | cons u us ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [remap,List.getElem?_cons_succ,ih]
      rw [show b+1+i = b+(i+1) by omega]

theorem shift_lift (r : ℕ → ℕ) (b : ℕ) (f : Fin n → Fin k)
    (h : ∀ i, (f i).val = liftAt r b i.val) :
    ∀ i, (shift f i).val = liftAt r (b+1) i.val := by
  rintro ⟨_|i,hi⟩
  · simp [shift,Compiler.lookup,liftAt]
  · simp [shift,Compiler.lookup,h,liftAt,Nat.succ_sub_succ_eq_sub]
    split <;> omega

theorem embed_eq (r : ℕ → ℕ) (b : ℕ) (p : Circuit n m) (f : Fin n → Fin k)
    (h : ∀ i, (f i).val = liftAt r b i.val) :
    ops (embed p f).circuit = remap r b (ops p) ∧
    ∀ i, ((embed p f).read i).val = liftAt r (b+(ops p).length) i.val := by
  induction p generalizing b k with
  | done => exact ⟨rfl,h⟩
  | step g p ih =>
    obtain ⟨a,e⟩ := ih (b+1) _ (shift_lift r b f h)
    simp only [embed,ops,remap,a,List.length_cons]
    rw [show b+((ops p).length+1) = b+1+(ops p).length by omega]
    refine ⟨congrArg (· :: _) ?_,e⟩
    cases g <;> simp [code,Compiler.rename,adjust,h]

theorem then_eq (r : ℕ → ℕ) (p : Plan n m) (q : Plan m k)
    (h : ∀ i, (p.read i).val = r i.val) (localRead : ∀ i, (q.read i).val < (ops q.circuit).length) :
    ops (p.thenDo q).circuit = ops p.circuit ++ remap r 0 (ops q.circuit) ∧
    ∀ i, ((p.thenDo q).read i).val = (q.read i).val := by
  obtain ⟨e,g⟩ := embed_eq r 0 q.circuit p.read (fun i => by simp [liftAt,h])
  simp only [Plan.thenDo,ops_join,e,Function.comp_apply,g,Nat.zero_add]
  exact ⟨trivial,fun i => if_pos (localRead i)⟩

def port (a b : ℕ → ℕ) (j : ℕ) := if j = 0 then a else b

def clockOps (p q : List Code) (a b : ℕ → ℕ) (t : ℕ) :=
  p ++ (List.range t).flatMap (fun j => remap (port a b j) 0 q)

theorem clock_eq (p : Plan n m) (q : Plan m m) (a b : ℕ → ℕ)
    (ha : ∀ i, (p.read i).val = a i.val) (hb : ∀ i, (q.read i).val = b i.val)
    (localRead : ∀ i, (q.read i).val < (ops q.circuit).length) (t : ℕ) :
    ops (clock p q t).circuit = clockOps (ops p.circuit) (ops q.circuit) a b t ∧
    ∀ i, ((clock p q t).read i).val = port a b t i.val := by
  induction t with
  | zero => exact ⟨by simp [clock,clockOps],ha⟩
  | succ t ih =>
    obtain ⟨e,g⟩ := then_eq _ (clock p q t) q ih.2 localRead
    simp only [clock,e,ih.1,clockOps,List.range_succ,List.flatMap_append,List.flatMap_singleton,
      List.append_assoc,g,hb]
    simp [port]

#print axioms clock_eq

end Study003.Stacks.Layout.Gate
