import GateNames

/-! Expand a sequence of gate records using the index of the gate
and its two relative input indices. All unused fields are zero. -/
namespace Study003.Stacks.Layout.Gate
open Gates Compiler Stream
variable {n m k l : ℕ} {V : Type}

abbrev Code := ℕ × Bool × ℕ × ℕ
def blank : Code := (0,false,0,0)

def code : Gates.Op n → Code
  | .const a => (0,a,0,0)
  | .neg i => (1,false,i.val,0)
  | .conj i j => (2,false,i.val,j.val)

def ops : {n m : ℕ} → Circuit n m → List Code
  | _,_,.done => []
  | _,_,.step g p => code g :: ops p

abbrev Line := Emit.Row Key

def cells (z b : ℕ) (c : Code) : List Line :=
  let v := fun j : ℕ => (z,1,b,j)
  if c.1 = 0 then [.one ⟨v 0,c.2.1⟩]
  else if c.1 = 1 then [.two (pos (pin z b c.2.2.1)) (pos (v 0))]
  else
    [.three (pos (v 1)) (pos (v 2)) (pos (v 5)),
     .three (neg (v 5)) (pos (v 3)) (pos (v 4)),
     .two (neg (v 0)) (pos (v 4)),
     .three (neg (pin z b c.2.2.1)) (pos (v 3)) (pos (v 4)),
     .three (neg (pin z b c.2.2.2)) (pos (v 2)) (pos (v 4))]

def bodyRows (z b : ℕ) (us : List Code) : List Line :=
  (List.range us.length).flatMap (fun i => cells z (b+i) (us[i]?.getD blank))

theorem body_cons (z b : ℕ) (c : Code) (us : List Code) :
    bodyRows z b (c::us) = cells z b c ++ bodyRows z (b+1) us := by
  simp only [bodyRows,List.length_cons,List.range_succ_eq_map,List.flatMap_cons,
    List.getElem?_cons_zero,Option.getD_some,Nat.add_zero,List.flatMap_map]
  simp [Function.comp_def,Nat.add_assoc,Nat.add_comm 1]

theorem make_eq (f : V → Key) (z b : ℕ) (g : Gates.Op n) (w : Fin n → V)
    (u : Local g → V) (hw : ∀ i, f (w i) = pin z b i.val)
    (hu : ∀ i, f (u i) = (z,1,b,slot g i)) :
    (make w g u).map (Dense.row f) = cells z b (code g) := by
  cases g <;> simp [make,cells,code,Dense.row,Dense.move,pos,neg,hu,hw,slot]
  decide

theorem run_eq (f : V → Key) (z b : ℕ) (p : Circuit n m) (w : Fin n → V)
    (u : Extra p → V) (hw : ∀ i, f (w i) = pin z b i.val)
    (hu : ∀ i, f (u i) = (z,1,extra p b i)) :
    (Stream.run p w u).map (Dense.row f) = bodyRows z b (ops p) ∧
    ∀ j, f (wires p w u j) = pin z (b+(ops p).length) j.val := by
  induction p generalizing b with
  | done => exact ⟨rfl,hw⟩
  | step g p ih =>
    have hv : f (u (.inl (out g))) = (z,1,b,0) := by
      rw [hu]
      change (z,1,b,slot g (out g)) = _
      rw [slot_zero]
    obtain ⟨r,s⟩ := ih (b+1) _ (fun i => u (.inr i)) (advance _ _ _ _ _ hv hw)
      (fun i => hu (.inr i))
    rw [Stream.run,List.map_append,r,ops,body_cons,List.length_cons,wires]
    rw [show b + ((ops p).length+1) = b+1+(ops p).length by omega]
    exact ⟨congrArg (· ++ _) (make_eq _ _ _ _ _ _ hw (fun i => hu (.inl i))),s⟩

def sideRows (z : ℕ) (a : Bool) (n : ℕ) (us : List Code) (j : ℕ) : List Line :=
  bodyRows z 0 us ++
    [.three ⟨control,a⟩ (neg (pin z us.length j)) (pos (z,2,0,0))] ++
    (List.range n).map (fun i =>
      .three ⟨control,!a⟩ (pos (z,0,i,0)) (pos (z,2,i+1,0)))

theorem branch_eq (f : V → Key) (z : ℕ) (p : Circuit n m) (j : Fin m)
    (v : V) (a : Bool) (w : Side p → V) (hv : f v = control)
    (hw : ∀ i, f (w i) = (z,sideCode p i)) :
    (Stream.branch p j ⟨v,a⟩ w).map (Dense.row f) = sideRows z a n (ops p) j.val := by
  obtain ⟨r,s⟩ := run_eq f z 0 p (fun i => w (.inl i)) (fun i => w (.inr (.inl i)))
    (by intro i; simp [hw,sideCode,pin]) (fun i => hw (.inr (.inl i)))
  simp only [Stream.branch,List.map_append,r,sideRows,List.map_cons,List.map_nil,
    Dense.row,Dense.move,neg,pos,hv,s,hw,sideCode,Nat.zero_add]
  rw [List.map_map,← List.map_coe_finRange n,List.map_map]
  simp only [Function.comp_def,Dense.row,Dense.move,Link.Atom.neg,hw,sideCode,hv]

theorem rows_eq (p : Circuit n m) (q : Circuit k l) (i : Fin m) (j : Fin l) :
    (inputRows p q i j).map (Dense.row (name p q)) =
    sideRows 1 false n (ops p) i.val ++ sideRows 2 true k (ops q) j.val := by
  rw [inputRows,List.map_append]
  exact congrArg₂ List.append
    (branch_eq _ 1 p i none false _ rfl (fun _ => rfl))
    (branch_eq _ 2 q j none true _ rfl (fun _ => rfl))

#print axioms rows_eq

end Study003.Stacks.Layout.Gate
