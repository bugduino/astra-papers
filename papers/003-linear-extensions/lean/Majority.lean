import Languages

/-!
One verifier with one extra witness bit. On the first half of the
witnesses use the positive test. On the other half complement the
negative test. This gives exactly the desired bias even at a tie.
-/
namespace Study003.Language
open Gates Uniform Tape
variable {n : ℕ}

def join (f : Bool → Env n → Bool) (w : Env (n+1)) :=
  if w 0 then f true (Fin.tail w) else !(f false (Fin.tail w))

theorem halves (f : Bool → Env n → Bool) :
    Fintype.card {w : Env (n+1) // join f w = true} =
      Fintype.card {w : Env n // f true w = true} +
      Fintype.card {w : Env n // ¬f false w = true} := by
  let e : (Bool × Env n) ≃ Env (n+1) := Fin.consEquiv (fun _ => Bool)
  let p (v : Bool × Env n) := if v.1 then f true v.2 = true else ¬f false v.2 = true
  have he : Fintype.card {w : Env (n+1) // join f w = true} =
      Fintype.card {v : Bool × Env n // p v} := by
    symm
    apply Fintype.card_congr
    apply Equiv.subtypeEquiv e
    rintro ⟨b,v⟩
    have eq : Fin.tail (e (b,v)) = v := by
      funext i
      exact Fin.cons_succ (α:=fun _ => Bool) b v i
    unfold join
    rw [eq]
    have hb : e (b,v) 0 = b := rfl
    cases b <;> simp [p,hb]
  rw [he]
  simp only [Fintype.card_subtype,Finset.card_filter,Fintype.sum_prod_type,Fintype.sum_bool]
  simp [p]

def coins (l : ℕ) := Uniform.width l + 1

theorem poly_coins : Poly coins := width_poly.add (.const 1)

def trial (t : Test) (xs : List Bool) (w : Env (coins xs.length)) :=
  join (check xs t) w

def votes (t : Test) (xs : List Bool) :=
  Fintype.card {w : Env (coins xs.length) // trial t xs w = true}

theorem bias (t : Test) (xs : List Bool) :
    (votes t xs : ℤ) - (2^(Uniform.width xs.length) : ℕ) = difference xs t := by
  have he : Fintype.card (Env (Uniform.width xs.length)) = 2^Uniform.width xs.length := by
    unfold Env
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  have le := Fintype.card_subtype_le (fun w => check xs t false w = true)
  rw [he] at le
  unfold votes trial coins
  rw [halves,Fintype.card_subtype_compl,he]
  unfold difference total
  omega

/-- Twice the accepting count equals the total number of bit strings,
or strictly exceeds it, precisely on yes instances of the respective
problem. This formulation involves no division or rounding. -/
theorem majority (t : Test) (m : Mode) (xs : List Bool) :
    yes t m xs ↔ compare m (2*votes t xs) (2^coins xs.length) := by
  rw [all_strings,coins,pow_succ]
  have h := bias t xs
  rw [difference] at h
  cases m <;> simp only [compare] <;> omega

#print axioms trial
#print axioms bias
#print axioms majority

/-- A fixed two-state tape machine. After t+1 steps its state records
the bit initially at position t. -/
def reader : Machine 2 where
  start := 0
  accept := 1
  next := fun _ b => if b then 1 else 0
  write := fun _ b => b
  move := fun _ _ => 1
  local_move := by intros; simp

theorem reader_moves (s : Config 2) (t : ℕ) (z : ℤ) :
    ((tick reader)^[t] s).tape z = s.tape (z+t) := by
  induction t generalizing z with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply',tick]
    change (if z + 1 = 0 then ((tick reader)^[t] s).tape 0
      else ((tick reader)^[t] s).tape (z + 1)) = _
    split <;> rw [ih] <;> congr 1 <;> omega

theorem reads_first (xs : List Bool) (w : Env n) (pos : 0 < n) :
    Tape.accepts reader (xs.length+1+xs.length+1) (load xs n) w ↔ w ⟨0,pos⟩ = true := by
  rw [Tape.accepts,Function.iterate_succ_apply',tick]
  simp only [reader_moves,zero_add]
  have h := load_witness xs n (⟨0,pos⟩ : Fin n)
  simp only [Nat.add_zero] at h
  change (if Sum.elim id w (load xs n ((xs.length+1+xs.length : ℕ) : ℤ))
    then (1 : Fin 2) else 0) = 1 ↔ _
  rw [h]
  cases he : w ⟨0,pos⟩ <;> simp [he]

def baseline (a : Family) : Family :=
  ⟨2,reader,a.width,fun l => l+1+l+1,a.width_poly,
    ((Poly.id.add (.const 1)).add .id).add (.const 1)⟩

theorem half_space (n : ℕ) :
    2 * Fintype.card {w : Env (n+1) // w 0 = true} = 2^(n+1) := by
  let e : (Bool × Env n) ≃ Env (n+1) := Fin.consEquiv (fun _ => Bool)
  have size : Fintype.card {w : Env (n+1) // w 0 = true} = Fintype.card (Env n) := by
    apply Fintype.card_congr
    refine ⟨fun w => Fin.tail w.val,fun v => ⟨e (true,v),rfl⟩,?_,?_⟩
    · intro w
      apply Subtype.ext
      change Fin.cons true (Fin.tail w.val) = w.val
      exact (congrArg (fun b => Fin.cons (α:=fun _ => Bool) b (Fin.tail w.val))
        w.property.symm).trans (Fin.cons_self_tail _)
    · intro v
      funext i
      exact Fin.cons_succ (α:=fun _ => Bool) true v i
  rw [size,pow_succ']
  simp [Env,Fintype.card_fun]

theorem half_count (a : Family) (xs : List Bool) (pos : 0 < a.width xs.length) :
    2 * (baseline a).accepted xs = 2^(a.width xs.length) := by
  have he : (baseline a).accepted xs =
      Fintype.card {w : Env (a.width xs.length) // w ⟨0,pos⟩ = true} := by
    apply Fintype.card_congr
    exact (Equiv.refl _).subtypeEquiv (fun w => reads_first xs w pos)
  rw [he]
  generalize a.width xs.length = n at pos ⊢
  cases n with
  | zero => omega
  | succ n => exact half_space n

/-- A single witness machine, with equality at one half or strict
majority. Requiring at least one coin keeps the half-count integral. -/
def balanced (m : Mode) (L : List Bool → Prop) : Prop :=
  ∃ a : Family, (∀ l, 0 < a.width l) ∧
    ∀ xs, L xs ↔ compare m (2*a.accepted xs) (2^a.width xs.length)

theorem to_source {m : Mode} {L : List Bool → Prop} (h : balanced m L) : source m L := by
  obtain ⟨a,hw,ha⟩ := h
  refine ⟨a,baseline a,fun xs => ?_⟩
  rw [ha,← half_count a xs (hw _)]
  cases m <;> simp only [compare] <;> omega

#print axioms reads_first
#print axioms half_count
#print axioms to_source

open Stream.Matrix Representation Domain

/-- Polynomial output size and charged work for the reduction of any
single-machine balanced test. The actual output is the same word for
the two poset questions. The right side counts accepting bit strings
of the explicit trial predicate. -/
theorem balanced_reduction {m : Mode} {L : List Bool → Prop} (h : balanced m L) :
    ∃ a b : Program, Poly (Stream.Matrix.limit a b) ∧
      Poly (fun n => bitCost (a.family.vertices b.family n)) ∧
      ∀ xs, work a b xs ≤ Stream.Matrix.limit a b xs.length ∧
        (build a b xs).length ≤ bitCost (a.family.vertices b.family xs.length) ∧
        Target (build a b xs) (a.family.vertices b.family xs.length)
          (a.family.accepted xs = b.family.accepted xs)
          (a.family.accepted xs > b.family.accepted xs) ∧
        Good (build a b xs) ∧
        ∀ t, (L xs ↔ yes t m (build a b xs)) ∧
          (L xs ↔ compare m (2*votes t (build a b xs)) (2^coins (build a b xs).length)) := by
  obtain ⟨a,b,hp,hq,f⟩ := reductions (to_source h)
  refine ⟨a,b,hp,hq,fun xs => ?_⟩
  obtain ⟨hw,hl,ht,hg,he⟩ := f xs
  exact ⟨hw,hl,ht,hg,fun t => ⟨he t,(he t).trans (majority t m _)⟩⟩

#print axioms balanced_reduction

end Study003.Language
