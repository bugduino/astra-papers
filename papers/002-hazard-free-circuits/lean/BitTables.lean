import BitSearch

/-!
Materialize the coefficient words and pairs of references. The order
agrees with the function enumeration, so even first-hit behavior is
preserved. The program stores rows of bits rather than function updates.
-/
namespace Hazard.Build.BinaryField.Scan
variable {d : ℕ}

def write : Row → ℕ → Bit → Job Row
  | [],_,_ => ⟨[],1⟩
  | _::xs,0,b => ⟨b::xs,2⟩
  | x::xs,n+1,b =>
    let t := write xs n b
    ⟨x::t.out,t.cost+2⟩

theorem write_spec (xs : Row) (i : ℕ) (b : Bit) :
    (write xs i b).out = xs.set i b ∧ (write xs i b).cost ≤ 2*xs.length+1 := by
  induction xs generalizing i with
  | nil => simp [write]
  | cons a xs ih =>
    cases i with
    | zero => simp [write]; omega
    | succ i =>
      have h := (ih i).2
      simp only [write,List.set_cons_succ,(ih i).1,List.length_cons]
      exact ⟨trivial,by omega⟩

theorem row_write (x : Word d) (i : Fin (d+1)) (b : Bit) :
    (write (row x) i.val b).out = row (Function.update x i b) := by
  rw [(write_spec _ _ _).1]
  apply List.ext_getElem
  · simp [row]
  · intro j h h'
    rw [List.getElem_set]
    simp only [row,List.getElem_ofFn]
    by_cases hj : i.val = j
    · subst j
      simp
    · simp [hj,Function.update_of_ne (show (⟨j,by simpa [row] using h'⟩ : Fin (d+1)) ≠ i by
        intro e
        exact hj (congrArg Fin.val e.symm))]

def jobs {α β : Type} (f : α → Job β) : List α → Job (List β)
  | [] => ⟨[],1⟩
  | a::as =>
    let x := f a
    let y := jobs f as
    ⟨x.out::y.out,x.cost+y.cost+3⟩

theorem jobs_spec {α β : Type} (f : α → Job β) (xs : List α) (b : ℕ)
    (h : ∀ a ∈ xs, (f a).cost ≤ b) :
    (jobs f xs).out = xs.map (fun x => (f x).out) ∧ (jobs f xs).cost ≤ loop xs.length b := by
  induction xs with
  | nil => simp [jobs,loop]
  | cons x xs ih =>
    specialize ih fun _ hi => h _ (List.mem_cons_of_mem _ hi)
    have := h x (List.mem_cons_self ..)
    simp only [jobs,List.map_cons,List.length_cons,ih.1,loop,Nat.succ_mul] at *
    exact ⟨trivial,by omega⟩

def generate (d : ℕ) : List (Fin (d+1)) → Job (List Row)
  | [] => ⟨[List.replicate (d+1) 0],d+2⟩
  | i::is =>
    let t := generate d is
    let u := jobs (fun p => write p.2 i.val p.1) ([0,1] ×ˢ t.out)
    ⟨u.out,t.cost+u.cost+2*t.out.length+2⟩

def raw (is : List (Fin (d+1))) : List (Word d) := functions [0,1] 0 is

theorem prod_map {A B C D : Type} (f : A → C) (g : B → D) (xs : List A) (ys : List B) :
    xs.map f ×ˢ ys.map g = (xs ×ˢ ys).map (fun p => (f p.1,g p.2)) := by
  induction xs <;> simp [List.product, *,Function.comp_def]

def genTime (d n : ℕ) := d+2+n*(loop (2*2^n) (2*(d+1)+1)+2*2^n+2)

theorem generate_spec (is : List (Fin (d+1))) :
    (generate d is).out = (raw is).map row ∧ (generate d is).cost ≤ genTime d is.length := by
  induction is with
  | nil =>
    simp [generate,genTime,raw,functions,row,List.replicate_succ]
  | cons i is ih =>
    let F := fun p : Bit × Row => write p.2 i.val p.1
    have H := jobs_spec F ([0,1] ×ˢ (generate d is).out) (2*(d+1)+1) (by
      rintro ⟨b,t⟩ ht
      rw [ih.1] at ht
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp (List.mem_product.mp ht).2
      simpa [F,row] using (write_spec (row x) i.val b).2)
    constructor
    · change (jobs F _).out = _
      rw [H.1,ih.1,← List.map_id (l:=[(0:Bit),1]),prod_map]
      simp only [F,raw,functions,List.map_map,Function.comp_def,id_eq,row_write]
    · have hlen : (generate d is).out.length = 2^is.length := by
        rw [ih.1,List.length_map,raw,functions_length]; rfl
      have hh := H.2
      rw [List.length_product,hlen] at hh
      change (jobs F _).cost ≤ loop (2*2^is.length) _ at hh
      change (generate d is).cost + (jobs F _).cost + 2*(generate d is).out.length + 2 ≤ _
      rw [hlen,List.length_cons]
      have hpow : 2^is.length ≤ (2:ℕ)^(is.length+1) := Nat.pow_le_pow_right (by decide) (by omega)
      have step : genTime d is.length +
          (loop (2*2^is.length) (2*(d+1)+1)+2*2^is.length+2) ≤ genTime d (is.length+1) := by
        unfold genTime
        rw [add_assoc (d+2),← Nat.succ_mul]
        unfold loop
        gcongr
      have := ih.2
      omega

/-- Build the shared row table, then its Cartesian square of pointers.
Charge for the degree indices and all cells of the product list. -/
def prepare (d : ℕ) : Job (List Row × List (Row × Row)) :=
  let r := generate d (List.finRange (d+1))
  let n := r.out.length
  ⟨(r.out,r.out ×ˢ r.out),r.cost+d+2+n+n*(3*n+1)+1⟩

def tableTime (d n : ℕ) :=
  d+2+(d+1)*(loop (2*n) (2*(d+1)+1)+2*n+2)+d+2+n+n*(3*n+1)+1

theorem prepared (d : ℕ) :
    (prepare d).out = (Rows d,pairs d) ∧ (prepare d).cost ≤ tableTime d (count d) := by
  obtain ⟨e,le⟩ := generate_spec (List.finRange (d+1))
  rw [List.length_finRange] at le
  change _ = Rows d at e
  simp only [prepare,e,rows_len]
  constructor
  · rw [Rows,prod_map]
    rfl
  · exact Nat.succ_le_succ (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right le _) _) _) _)

#print axioms prepared

end Hazard.Build.BinaryField.Scan
