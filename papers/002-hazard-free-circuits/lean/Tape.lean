import HeapTime

/-! The canonical input image, unambiguous decoding of gate records,
and a polynomial bound on the unfolded size of either tape. -/
namespace Hazard.Machine
open Cell Build Emit

def cells : Cell → ℕ
  | nil => 1
  | Cell.pair x y => cells x + cells y + 1

def loadHeap (h : Heap) : Cell → Out
  | nil => ⟨h,0,1⟩
  | Cell.pair x y =>
    let a := loadHeap h x
    let b := loadHeap a.heap y
    (alloc b.heap a.ptr b.ptr).more (a.time+b.time)

theorem load_ok (h : Heap) (x : Cell) : Tracks h (loadHeap h x) (x,cells x) := by
  induction x generalizing h with
  | nil => exact ⟨List.prefix_refl _,.nil,rfl,Nat.le_succ _⟩
  | pair a b ia ib => exact (ia h).cons (ib _)

theorem num_size (n : ℕ) : cells (num n) = 2*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [num_succ,cells,cells,ih];omega

theorem flag_size (b : Bool) : cells (Cell.flag b) ≤ 3 := by cases b <;> decide

theorem num_eq (a b : ℕ) : num a = num b ↔ a = b :=
  ⟨fun h => by simpa using congrArg (fun c => c.spine.length) h,congrArg _⟩

theorem flag_eq (a b : Bool) : Cell.flag a = Cell.flag b ↔ a = b := by
  cases a <;> cases b <;> decide

variable {n : ℕ}

theorem ins_injective : Function.Injective (ins (n:=n)) := by
  intro x y
  cases x <;> cases y <;> simp [ins,flag_eq,num_eq,Fin.ext_iff] <;> simp [Cell.flag]

theorem tape_injective : Function.Injective (tape (n:=n)) := by
  intro x y e
  have E := congrArg Cell.spine e
  simp only [tape,series,spine_line] at E
  exact List.map_injective_iff.mpr ins_injective E

theorem record_size {op : Op (Fin n)} {s : ℕ} (ok : op.readyAt s) :
    cells (ins op) + 1 ≤ 4*(n+s)+18 := by
  cases op with
  | con b =>
    have := flag_size b
    simp only [ins,cells]
    omega
  | inp i =>
    have := flag_size true
    simp only [ins,cells,num_size]
    omega
  | neg p =>
    have := flag_size true
    simp only [Op.readyAt] at ok
    simp only [ins,cells,num_size]
    omega
  | gate b p q =>
    have := flag_size true
    have := flag_size b
    simp only [Op.readyAt] at ok
    simp only [ins,cells,num_size]
    omega

theorem tape_size (s : Bank n) (ok : valid s) :
    cells (tape s) ≤ s.length * (4*(n+s.length)+18) + 1 := by
  induction s with
  | nil => rw [List.length_nil,zero_mul];exact Nat.le_refl 1
  | cons op s ih =>
    have H := record_size (s:=s.length) (op:=op) ok.1
    have G := ih ok.2
    change cells (Cell.pair (ins op) (tape s)) ≤ _
    rw [cells,List.length_cons,Nat.succ_mul]
    have := Nat.mul_le_mul_left s.length
      (show 4*(n+s.length)+18 ≤ 4*(n+(s.length+1))+18 by omega)
    omega

theorem input_size (x : Case) :
    cells x.input ≤ 32*(x.n+x.src.length+1)^2 := by
  have H := tape_size x.src x.ok
  have L := x.le
  simp only [Case.input,cells,num_size]
  nlinarith [Nat.zero_le (x.n*x.src.length),Nat.zero_le (x.n^2),Nat.zero_le (x.src.length^2)]

theorem output_nonempty {x : Case} {s : Bank x.n} {d : ℕ} (H : Correct d x s) : s ≠ [] := by
  intro E
  have h := H.2.2.1 (fun _ => false)
  rw [E,signal_in x.src x.ok x.nonempty] at h
  contradiction

theorem expressible (c : Circuit (Fin n)) :
    ∃ src : Bank n, valid src ∧ src ≠ [] ∧ src.length ≤ c.size ∧
      ∀ w, signal src w = c.run w := by
  obtain ⟨V,L,_,H⟩ := serialize c
  refine ⟨_,V,?_,L,H⟩
  intro E
  have h := H (fun _ => some false)
  rw [E,complete_run] at h
  contradiction

#print axioms tape_injective
#print axioms input_size

end Hazard.Machine
