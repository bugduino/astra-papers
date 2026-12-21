import BitOrder
import ReductionSAT
namespace PriceTime.Extension
open Astra Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16000
open Astra.Finite.Cubic
attribute [local irreducible] Cubic.t Cubic.v Cubic.b Cubic.a Cubic.q Cubic.d Cubic.L Cubic.M Cubic.index Cubic.canonical
variable {α : Type} {Γ : Ctx α}

/-- Use the conventional three-literal source with positive variable
    and clause counts. Repetitions and arbitrary signs are allowed. -/
structure Instance where
  n : ℕ
  c : ℕ
  hn : 0 < n
  hc : 0 < c
  F : CNF.Formula n c

def dataBits (n c : ℕ) := ((n+1)*3)*c
def input (x : Instance) := Radix.key _ x.F
lemma inputFits (x : Instance) : input x < 2^dataBits x.n x.c := by
  have t : input x < Radix.size (CNF.Formula x.n x.c) := (Radix.code x.F).isLt
  have h : Radix.size (CNF.Lit x.n) = 2*x.n := rfl
  change input x < Radix.size (Fin x.c → Fin 3 → CNF.Lit x.n) at t
  rw [arrSize,arrSize,h,finSize,finSize] at t
  rw [dataBits,pow_mul,pow_mul]
  apply t.trans_le
  apply Nat.pow_le_pow_left; apply Nat.pow_le_pow_left
  rw [pow_succ']
  exact Nat.mul_le_mul_left 2 (Nat.lt_two_pow_self.le)
def base := pair Instance.n Instance.c
def cfg : Ctx Instance := put base id input
def N (x : Instance) := amount x.n x.c
def idx (x : Instance) := Cubic.index (N x)
def size (x : Instance) := M (idx x)
theorem fit (x : Instance) : 4096*M (idx x) ≤ N x := (index_spec (big x.n x.c)).1

lemma nums : Fast cfg Instance.n ∧ Small cfg Instance.n ∧
    Fast cfg Instance.c ∧ Small cfg Instance.c := by
  obtain ⟨a,b,c,d⟩ := pairFast Instance.n Instance.c
  exact ⟨a.put id input,b.put id input,c.put id input,d.put id input⟩
lemma data : Fast base (fun x => dataBits x.n x.c) ∧ Small base (fun x => dataBits x.n x.c) := by
  obtain ⟨a,b,c,d⟩ := pairFast Instance.n Instance.c
  exact ⟨((a.add (.num 1)).mul (.num 3)).mul c,((b.add (.num 1)).mul (.num 3)).mul d⟩

lemma parameters : Fast cfg N ∧ Small cfg N := by
  obtain ⟨a,b,c,d⟩ := nums
  exact ⟨(Fast.num (4096*M 0)).add ((Fast.num (2^96)).mul
    (a.add ((Fast.num 1024).mul ((c.add (.num 1)).pow 2)))),
    (Small.num (4096*M 0)).add ((Small.num (2^96)).mul
    (b.add ((Small.num 1024).mul ((d.add (.num 1)).pow 2))))⟩
theorem layout : Table cfg idx := Table.make (parameters.1.table parameters.2)
  parameters.2.table parameters.2 fit

end
end PriceTime.Extension
