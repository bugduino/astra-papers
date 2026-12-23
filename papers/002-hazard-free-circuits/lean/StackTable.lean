import StackConstruction

/-! An explicit finite transition table. At execution time there is no
program syntax on a work tape and no access to the pointer evaluator.
Only the control state and eight top symbols index the table. -/
namespace Hazard.Machine.Binary
open Edit

theorem finite_ports (α : Type) [Finite α] : Finite (Ports α) := by
  apply Finite.of_injective (fun m : Ports α => (m.d,m.s,m.f,m.h,m.z,m.a,m.i,m.o))
  rintro ⟨_,_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_,_⟩ h
  simp only [Prod.mk.injEq,Ports.mk.injEq] at h ⊢
  exact h

theorem finite_edits : Finite Edit := by
  apply Finite.of_injective (fun e : Edit => match e with
    | stay => (false,false) | pop => (false,true) | push b => (true,b))
  intro e f h
  cases e <;> cases f <;> simp_all

def unchanged : Ports Edit := ⟨stay,stay,stay,stay,stay,stay,stay,stay⟩

structure Device (Q : Type) where
  initial : Q
  halt : Q
  table : Q → Tops → Q × Ports Edit
  stopped : ∀ t, table halt t = (halt,unchanged)

theorem finite_table (Q : Type) [Finite Q] : Finite (Q × Tops) ∧ Finite (Q × Ports Edit) := by
  letI : Finite Edit := finite_edits
  letI : Finite (Ports Edit) := finite_ports _
  letI : Finite Tops := finite_ports _
  constructor <;> infer_instance

variable {Q : Type}

def Device.step (b : Device Q) (c : Q × Mem) : Q × Mem :=
  let v := b.table c.1 (heads c.2)
  (v.1,applyEdits v.2 c.2)

def Device.runFor (b : Device Q) : ℕ → Q × Mem → Q × Mem
  | 0,c => c
  | t+1,c => b.runFor t (b.step c)

def initialMemory (input : Bits) : Mem := ⟨[],[],[],[],[],[],input,[]⟩

def row : PC → Tops → PC × Ports Edit
  | [],_ => ([],unchanged)
  | .act a :: k,t => (k,a t)
  | .seq p q :: k,_ => (p :: q :: k,unchanged)
  | .cond b p q :: k,t => ((if b t then p else q) :: k,unchanged)
  | .loop b p :: k,t => (if b t then p :: .loop b p :: k else k,unchanged)

theorem row_spec (k : PC) (m : Mem) :
    tick (k,m) = ((row k (heads m)).1,applyEdits (row k (heads m)).2 m) := by
  cases k with
  | nil => rfl
  | cons p k => cases p <;> rfl

def symbol : Option Bool → Bits
  | none => []
  | some b => [b]

theorem realize_heads (t : Tops) : ∃ m : Mem, heads m = t := by
  have H (b : Option Bool) : (symbol b).head? = b := by cases b <;> rfl
  refine ⟨⟨symbol t.d,symbol t.s,symbol t.f,symbol t.h,symbol t.z,
    symbol t.a,symbol t.i,symbol t.o⟩,?_⟩
  simp [heads,H]

abbrev Label (p : Cmd) := {k : PC // k ∈ counters p}

theorem finite_labels (p : Cmd) : Finite (Label p) := (counters p).finite_toSet.to_subtype

theorem legal_row (p : Cmd) (k : Label p) (t : Tops) : (row k.val t).1 ∈ counters p := by
  obtain ⟨x,h⟩ := realize_heads t
  rw [← h,← show (tick (k.val,x)).1 = (row k.val (heads x)).1 by rw [row_spec]]
  have K := k.property
  simp only [counters,List.mem_cons] at K ⊢
  rcases K with e | e
  · rw [e]; exact .inl rfl
  · exact closed _ _ _ _ e

def device (p : Cmd) : Device (Label p) where
  initial := ⟨[p],List.mem_cons_of_mem _ (entry _ _)⟩
  halt := ⟨[],List.mem_cons_self⟩
  table k t := (⟨(row k.val t).1,legal_row p k t⟩,(row k.val t).2)
  stopped _ := rfl

def erase {p : Cmd} (v : Label p × Mem) : Config := (v.1.val,v.2)

theorem corresponds (p : Cmd) (n : ℕ) (v : Label p × Mem) :
    erase ((device p).runFor n v) = drive n (erase v) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [Device.runFor,ih,drive]
    exact congrArg (drive n) (row_spec v.1.val v.2).symm

theorem table_run {p : Cmd} {input output : Bits} {t : ℕ}
    (h : Delivers p input output t) :
    ∃ n ≤ t, ∃ m : Mem,
      (device p).runFor n ((device p).initial,initialMemory input) = ((device p).halt,m) ∧
        m.i = [] ∧ m.o = output := by
  obtain ⟨n,l,m,e,r,w⟩ := h
  refine ⟨n,l,m,?_,r,w⟩
  have H := corresponds p n ((device p).initial,initialMemory input)
  change erase _ = drive n (start p input) at H
  rw [e] at H
  have R := congrArg Prod.snd H
  exact Prod.ext (Subtype.ext (congrArg Prod.fst H)) R

open Emit

/-- The full statement with the two equivalences and the time and
size bounds exposed. All controller choices precede the input. -/
theorem circuit_compiler :
    ∃ (Q : Type) (_ : Finite Q) (b : Device Q) (c d : ℕ),
    ∀ (n k : ℕ), 1 ≤ k → k ≤ n → ∀ src : Bank n, valid src → src ≠ [] →
    ∃ (out : Bank n) (t : ℕ) (m : Mem),
      b.runFor t (b.initial,initialMemory
        (bits (.pair (Cell.num n) (.pair (Cell.num k) (tape src))))) = (b.halt,m) ∧
      m.i = [] ∧ m.o = bits (tape out) ∧
      t ≤ 2^(c*k)*(n+src.length+1)^c ∧
      valid out ∧ out ≠ [] ∧ out.length ≤ 2^(d*k)*(n+1)^d*(src.length+1) ∧
      (∀ a : Fin n → Bool, signal out (fun i => some (a i)) = signal src (fun i => some (a i))) ∧
      ∀ w : Fin n → Option Bool, (Finset.univ.filter (fun i => w i = none)).card ≤ k →
        ∀ v : Bool, signal out w = some v ↔
          ∀ a : Fin n → Bool, (∀ i z, w i = some z → a i = z) →
            signal src (fun i => some (a i)) = some v := by
  obtain ⟨p,c,d,H⟩ := bit_construction
  refine ⟨Label p,finite_labels p,device p,c,d,?_⟩
  intro n k h l src V N
  obtain ⟨out,ne,⟨vo,size,agree,safe⟩,run⟩ := H ⟨n,k,h,l,src,V,N⟩
  obtain ⟨t,cost,m,stop,read,write⟩ := table_run run
  exact ⟨out,t,m,stop,read,write,cost,vo,ne,size,agree,safe⟩

#print axioms finite_table
#print axioms circuit_compiler

end Hazard.Machine.Binary
