import StackExecute
import StackTape

/-! Composition with the hazard-free compiler. The quantified program
receives only a string of bits. Neither the clock bound nor the
resulting circuit is an argument to the transition function. -/
namespace Hazard.Machine.Binary
open Build Emit

def compile (code : Code) := readTag ;;ₛ emit code ;;ₛ writeTag

def start (p : Cmd) (input : Bits) : Config :=
  ([p],⟨[],[],[],[],[],[],input,[]⟩)

/-- The controller has halted and the output stack holds the whole
answer. Unused heap records can remain on the working stacks. -/
def Delivers (p : Cmd) (input output : Bits) (limit : ℕ) :=
  ∃ n ≤ limit, ∃ m : Mem, drive n (start p input) = ([],m) ∧ m.i = [] ∧ m.o = output

theorem frozen {p : Cmd} {i o : Bits} {k : ℕ} (h : Delivers p i o k) (t : ℕ) (l : k ≤ t) :
    (drive t (start p i)).2.o = o := by
  obtain ⟨n,b,m,e,_,r⟩ := h
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (b.trans l)
  rw [drive_add,e,halted];exact r

theorem unique {p : Cmd} {i u v : Bits} {a b : ℕ}
    (h : Delivers p i u a) (k : Delivers p i v b) : u = v :=
  (frozen h (max a b) (le_max_left _ _)).symm.trans (frozen k _ (le_max_right _ _))

theorem input_injective : Function.Injective (fun x : Case => bits x.input) := by
  rintro ⟨n,k,h,e,s,V,N⟩ ⟨m,l,r,t,u,W,U⟩ eq
  have E := bits_injective eq
  simp only [Case.input,Cell.pair.injEq,num_eq] at E
  obtain ⟨rfl,rfl,E⟩ := E
  have := tape_injective E
  subst u
  rfl

theorem output_injective {n : ℕ} : Function.Injective (fun a : Bank n => bits (tape a)) :=
  fun _ _ h => tape_injective (bits_injective h)

def overhead (t : ℕ) := rate t * t + 4

theorem simulation (code : Code) (x : Case) (out : Bank x.n) (T : ℕ)
    (R : Reads (compileOnHeap code x).heap (compileOnHeap code x).ptr (tape out))
    (size : (compileOnHeap code x).heap.length ≤ (compileOnHeap code x).time)
    (cost : (compileOnHeap code x).time + cells (tape out) ≤ T) :
    Delivers (compile code) (bits x.input) (bits (tape out)) (overhead T) := by
  let v := loadHeap [] x.input
  let w := execute code v.heap v.ptr
  have V := load_ok [] x.input
  have W := simulate code V.result
  have h : w.heap.length ≤ T := size.trans ((Nat.le_add_right _ _).trans cost)
  have g : v.heap.length ≤ T := W.grows.length_le.trans h
  obtain ⟨L,reader⟩ := load [] [] [] [] [] x.input (g:=[]) (M:=T) (by simp [Legal]) g
  obtain ⟨L',body⟩ := implements code V.result L h
  have writer := dump [] [] [] [] [] R L' h
  rw [List.append_nil] at reader writer
  have read := reader _ 1 (Can.done rfl)
  have write := writer _ 1 (Can.done rfl)
  have run := read.seq ((body [] [] [] [] []).seq write)
  obtain ⟨n,l,eval⟩ := run
  refine ⟨n,l.trans ?_,_,eval [],rfl,rfl⟩
  have Q : w.time+v.time+cells (tape out) ≤ T := cost
  have A : v.time = cells x.input := V.clock
  rw [A] at Q
  have B := Nat.mul_le_mul_left (rate T) Q
  simp only [Nat.mul_add] at B
  dsimp only [v,w,overhead] at *
  omega

theorem overhead_bound (p : ℕ) :
    Fits compiler (fun x => overhead (2^(p*x.k)*(x.n+x.src.length+1)^p)) := by
  have H := timeFits p
  have U := ((Fits.const 4).times H).plus (.const 16)
  have C := (H.times U).plus U
  exact (((Fits.const 200).times C).times H).plus (.const 4)

/-- One finite controller and two fixed exponents, chosen before the
input. Correct includes validity, node count, Boolean equivalence and
both stable-value equivalences for every placement of the stars. -/
theorem bit_construction : ∃ (p : Cmd) (c d : ℕ), ∀ x : Case,
    ∃ out : Bank x.n, out ≠ [] ∧ Correct d x out ∧
    Delivers p (bits x.input) (bits (tape out))
      (2^(c*x.k)*(x.n+x.src.length+1)^c) := by
  obtain ⟨code,a,d,H⟩ := construction
  obtain ⟨c,C⟩ := overhead_bound a
  refine ⟨compile code,c,d,fun x => ?_⟩
  obtain ⟨out,R,N,V,G,T⟩ := H x
  obtain ⟨n,l,z⟩ := simulation code x out _ R G T
  have U := C x
  change _ ≤ (2^x.k*(x.n+x.src.length+1))^c at U
  rw [mul_pow,← pow_mul,mul_comm x.k] at U
  exact ⟨out,N,V,n,l.trans U,z⟩

#print axioms finite_control
#print axioms unique
#print axioms input_injective
#print axioms output_injective
#print axioms simulation
#print axioms bit_construction

end Hazard.Machine.Binary
