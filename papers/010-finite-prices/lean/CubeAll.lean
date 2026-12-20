import CubeLaw
namespace Astra.Finite.Cubic
noncomputable section
set_option exponentiation.threshold 2048
set_option synthInstance.maxSize 4096
open Classical Finset
variable {i N B : ℕ}
def index (N : ℕ) := Nat.findGreatest (fun i => 4096*M i ≤ N) N
lemma index_spec (big : 4096*M 0 ≤ N) :
    4096*M (index N) ≤ N ∧ N < 2^96*M (index N) := by
  let p := fun i => 4096*M i ≤ N
  have low (j : ℕ) : j ≤ 4096*M j := by
    have hh : j ≤ v j := Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by decide) (by omega))
    have := Nat.le_self_pow (by decide : 3 ≠ 0) (v j)
    unfold M; omega
  refine ⟨Nat.findGreatest_spec (P:=p) (Nat.zero_le _) big,?_⟩
  have he (j) : 4096*M (j+1) = 2^96*M j := by
    have h : v (j+1) = 2^28*v j := by
      unfold v; rw [←pow_add]
      refine congrArg (fun n : ℕ => (2:ℕ)^n) ?_; omega
    unfold M; rw [h]; ring
  rw [←he]
  by_contra! h
  have hh : index N+1 ≤ index N := Nat.le_findGreatest (P:=p)
    ((low _).trans h) h
  omega

lemma power (space : 4096*M i ≤ N) (upperN : N < 2^96*M i) :
    N ≤ 2^336*r i ∧ N^4 ≤ (2^660 * (Nat.log 2 N)^2 * (E i*r i))^3 := by
  have hc : M i ≤ N := by omega
  have hv := vp i
  have log : L i ≤ Nat.log 2 N := by
    apply Nat.le_log_of_pow_le (by decide)
    rw [ident]
    have := Nat.le_self_pow (by decide : 3 ≠ 0) (v i)
    unfold M at hc; omega
  have he := Nat.pow_le_pow_left (show s i ≤ 2*Nat.log 2 N from (upper i).trans (by omega)) 2
  have hl := Nat.mul_le_mul_right (E i * v i^3) he
  have hy := congrArg (fun x => x*v i^3) (ratio i)
  have he' : v i^4 ≤ 2^82*(Nat.log 2 N)^2*(E i*v i^3) := by
    ring_nf at hl hy ⊢; omega
  constructor
  · unfold r; unfold M at upperN; omega
  refine (Nat.pow_le_pow_left upperN.le 4).trans ?_
  have h4 := Nat.pow_le_pow_left he' 3
  unfold M r
  ring_nf at h4 ⊢
  omega

theorem all_lengths (big : 4096*M 0 ≤ N) :
    let i := index N
    let fit := (index_spec big).1
    Nonempty (Setup i) ∧ Fintype.card (J i N) = N ∧
    N ≤ 2^336*r i ∧ N^4 ≤ (2^660*(Nat.log 2 N)^2*(E i*r i))^3 ∧
    ∀ s : Setup i, ∀ B, N ≤ B →
      Guarantee (s.family fit) (s.price fit B) B (steps i) (r i) (E i*r i) (r i) := by
  obtain ⟨a,b⟩ := index_spec big
  obtain ⟨ha,hb⟩ := power a b
  exact ⟨available _,(full a).1,ha,hb,fun s _ size => s.result a size⟩

#print axioms all_lengths
end
end Astra.Finite.Cubic
