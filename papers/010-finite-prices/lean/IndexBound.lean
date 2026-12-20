import IndexBank
import MakePair
namespace Astra.Build
noncomputable section
open Classical Finset Cert Finite

lemma pair_steps {I O Y Z : Type} {d e : ℕ} {f : BitVec I → BitVec Y} {g : BitVec O → BitVec Z}
    (hf : Block id f d) (hg : Block id g e) :
    (pairBlock hf hg).steps = hf.steps+1+(hg.steps+1)+5 := by
  simp only [pairBlock,Block.join_steps,Block.input_steps,Block.pull]

lemma search_mono {d D w d' D' w' : ℕ} (a : d ≤ d') (b : D ≤ D') (c : w ≤ w') :
    bankSearch d D w ≤ bankSearch d' D' w' := by
  unfold bankSearch fx tx tensors layer linear stretch
  ring_nf
  gcongr
end
end Astra.Build

namespace Astra.Finite.Packed
noncomputable section
open Classical Finset Bank Cert Build
set_option synthInstance.maxSize 8192
set_option exponentiation.threshold 2048
variable {i o C l : ℕ}

def tree (s : Setup i) (hc : multiplier 256 ≤ (2:ℤ)^C) (o : ℕ) (x : X i) :=
  let cap := caps s.big hc
  pairBlock (bank (Fixed.relabeled s.order) (Fixed.re_cap s.order) (s.routes x.1)
    (s.batch x) (W C i) cap.1 cap.2.1) (Build.groups (Fixed.fixed o) (Fixed.capacity o))

def ceiling (C l : ℕ) :=
  bankSearch (1024*(2*l)) (200*(2*l)) (W C (2*l)) + 1 + (groupSearch+1) + 5

theorem depth_of_search (s : Setup i) (hc : multiplier 256 ≤ (2:ℤ)^C)
    (hi : Fits C l i) (o : ℕ) (x : X i) :
    (tree s hc o x).steps ≤ ceiling C l := by
  have le : i ≤ 2*l := by have := (base hi.1).2.2.2; have := hi.2.2.1; unfold L at *; omega
  have hj : 2*j i ≤ 1024*(2*l) := by have := jle hi.1; omega
  unfold tree ceiling
  rw [pair_steps]
  gcongr
  · exact (bank_steps _ _ _ _ _ _ _).trans (search_mono hj (by omega) (Nat.mul_le_mul_left _ le))
  · exact group_steps _ _
#print axioms depth_of_search
end
end Astra.Finite.Packed
