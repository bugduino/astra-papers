import Tape

/-! A deterministic program on numeric addresses. The time bound
includes building the input heap and a traversal of the output even
when shared cells are visited once for each occurrence. -/
namespace Hazard.Machine
open Cell Build Emit

def compileOnHeap (code : Code) (x : Case) : Out :=
  let v := loadHeap [] x.input
  (execute code v.heap v.ptr).more v.time

theorem on_heap (code : Code) (x : Case) :
    Tracks [] (compileOnHeap code x)
      ((run code x.input).1,cells x.input+(run code x.input).2) := by
  have H := load_ok [] x.input
  exact H.chain (simulate code H.result) 0

theorem timeFits (a : ℕ) :
    Fits compiler (fun x => 2^(a*x.k)*(x.n+x.src.length+1)^a) := by
  refine ⟨a,fun x => ?_⟩
  change _ ≤ (2^x.k*(x.n+x.src.length+1))^a
  rw [mul_pow,← pow_mul,mul_comm x.k]

theorem construction : ∃ (code : Code) (c d : ℕ), ∀ x : Case,
    let v := compileOnHeap code x
    ∃ out : Bank x.n, Reads v.heap v.ptr (tape out) ∧ out ≠ [] ∧ Correct d x out ∧
      v.heap.length ≤ v.time ∧
      v.time + cells (tape out) ≤ 2^(c*x.k)*(x.n+x.src.length+1)^c := by
  obtain ⟨code,a,d,H⟩ := uniform
  choose out read tm good using H
  have L : Fits compiler (fun x => (out x).length) := by
    apply ((timeFits d).times (sourceOK.bound.plus (Fits.const 1))).mono
    intro x
    exact (good x).2.1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by omega) _)))
  have S : Fits compiler (fun x => cells (tape (out x))) :=
    ((L.times (((Fits.const 4).times (countN.bound.plus L)).plus (.const 18))).plus (.const 1)).mono
      fun x => tape_size _ (good x).1
  have I : Fits compiler (fun x => cells x.input) := by
    apply ((Fits.const 32).times (timeFits 2)).mono
    intro x
    exact (input_size x).trans (Nat.mul_le_mul_left _
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))))
  have T : Fits compiler (fun x => (run code x.input).2) := (timeFits a).mono tm
  obtain ⟨c,C⟩ := (I.plus T).plus S
  refine ⟨code,c,d,fun x => ?_⟩
  have V := on_heap code x
  have A := V.result
  simp only [read] at A
  refine ⟨out x,A,output_nonempty (good x),good x,by simpa using V.space,?_⟩
  rw [V.clock]
  have B := C x
  change _ ≤ (2^x.k*(x.n+x.src.length+1))^c at B
  rw [mul_pow,← pow_mul,mul_comm x.k] at B
  exact B

#print axioms construction

end Hazard.Machine
