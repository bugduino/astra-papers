import IndexBound
import WalkWork
import Third
import ReductionSAT
import Priorities
namespace Astra.Finite
noncomputable section
open Classical Finset
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
set_option exponentiation.threshold 2048
section
variable {m q h l d e z j y t k R b a g ell u w r n i o N B : ℕ}

/-- Length-dependent tables and search domains for an instance.
    Table entries, addresses and rotation steps are counted separately.
    The number of different seeds is not a table size. -/
structure Tables (m q l d t k b a addresses n : ℕ) : Prop where
  sites : m ≤ n
  occurrences : m*d ≤ n^2
  labels : 2^l ≤ n
  slots : q*t ≤ 2*n^2
  field : ∀ ht : 0 < t, prime ht ≤ 2*n^100 ∧ root (prime_spec ht).1 < 2*n^100
  chirps : b*(2*k)+t ≤ 2*n^2+n
  random : addresses ≤ 2*n^5
  states : Walk.bits (Walk.lev (d*l)) ≤ 368*(n^2+1)
  walk : Walk.Steps (Walk.run (d*l)) (1024*(n^2+1)^2)

lemma tables (s : Factory m q h l d e z j y t k R b a g ell u w r)
    (hm : m ≤ n) (ht : t ≤ n) (hl : 2^l ≤ n) (hd : d ≤ n) (hu : d*l ≤ n^2)
    {c : ℕ} (addr : c ≤ 2*n^5) : Tables m q l d t k b a c n := by
  have hb : b ≤ n := (Nat.le_mul_of_pos_right _ s.ap).trans (s.ba.trans ht)
  have hk := s.kt.trans ht
  have hq := s.spread.trans (Nat.mul_le_mul_left 2 hl)
  refine ⟨hm,by rw [pow_two]; exact Nat.mul_le_mul hm hd,hl,?_,?_,?_,addr,?_,?_⟩
  · rw [pow_two,←mul_assoc]; exact Nat.mul_le_mul hq ht
  · intro ht'
    have h := (prime_spec ht').2.2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 100))
    exact ⟨h,(root_spec (prime_spec ht').1).1.trans_le h⟩
  · rw [mul_left_comm b,pow_two]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul hb hk)) ht
  · exact (Walk.width _).2.1.trans (by gcongr)
  · exact .more (Walk.run_steps _) (by gcongr)

end
variable {i o l N : ℕ}
set_option maxRecDepth 4096

namespace Cubic
theorem resources (fit : 4096*M i ≤ N) :
    Tables (M i) (q i) (L i) (d i) (t i) (v i) (b i) (a i)
      (Fintype.card (Addresses (v i) (b i) (a i))) N ∧
    Walk.Steps (Walk.long i) (512*N) ∧ Fintype.card (D i) ≤ N ∧
    ∀ x, word x ∈ (canonical i).family fit ↔ accepts (canonical i).data (extra fit) x := by
  have hm : M i ≤ N := by omega
  obtain ⟨hd,ht,hl⟩ := run_scale fit
  have hx : N ≤ N^2 := Nat.le_self_pow (by decide) _
  refine ⟨tables (scale i) hm ht hl ((room i).1.trans hm) (hd.trans hx) ?_,
    .more (Walk.long_steps i) (by rw [card]; gcongr), (rows i).trans hm,?_⟩
  · simp only [Addresses,Fintype.card_prod,Fintype.card_fin]
    rw [mul_assoc]
    have hn := (scale i).kt.trans ht
    have hu := (scale i).ba.trans ht
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul hn hu).trans
      (by rw [←pow_two]; exact Nat.pow_le_pow_right (by have := mp i; omega) (by decide)))
  · intro x
    have hw : Fintype.card (X i) ≤ Fintype.card (U i → Bool) := by
      rw [report_size,Fintype.card_fin]; exact header i
    have hh := check_word (X:=X i) (U:=U i) (I:=I i) (P:=P i) (T:=T i N) (D:=D i) (H:=H i) (canonical i).data (extra fit) hw x
    have he : (canonical i).tag = Radix.inject (I:=X i) (J:=U i → Bool) hw := by
      dsimp only [canonical]
    rw [Setup.family,he]
    exact hh
#print axioms resources
end Cubic

namespace Packed
open Bank Cert
theorem resources (hi : Fits constant l i) (ho : Fixed.factor l * Fixed.dist o ≤ l) :
    let n := 2^110*(2*l)^2
    Tables (M i) (Q i) (L i) (D i) (U i) (K i) (F i) (A i)
      (Fintype.card (Address i)) n ∧
    Walk.Steps (Walk.long (ix i)) (512*(2*l)) ∧ Walk.Steps (Walk.long o) (512*l) ∧
    Fintype.card (Rows i) ≤ 2*l ∧
    2^600*s i ≤ 2^85*l ∧ 2^(2*j i) ≤ (2*l)^4 ∧
    4^(2*j i) ≤ (2*l)^8 ∧ 512^(200*i) ≤ (2*l)^2 ∧
    (∀ x, (tree (canonical hi.1) fixed o x).steps ≤ ceiling constant l) := by
  intro n
  obtain ⟨h1,h2,h3,h4,ht,hu,hm⟩ := run_scale hi
  have hz : 2*l ≤ n := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
    (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  have hn := hm.trans hz
  have hl := (base hi.1).2.1.trans hn
  rw [←vpow] at hl
  have hd := (base hi.1).2.2.1.trans hn
  refine ⟨tables (scale hi.1) hn ht hl hd (hu.trans (Nat.pow_le_pow_left hz _)) ?_,
    .more (Walk.long_steps _) (Nat.mul_le_mul_left _ hm),
    .more (Walk.long_steps _) (Nat.mul_le_mul_left _ (Fixed.budget ho).1),
    (rows hi.1).trans hm,h1,h2,h3,h4,depth_of_search _ fixed hi o⟩
  exact (address hi.1).trans ((Nat.pow_le_pow_left hn 5).trans (by omega))
#print axioms resources
end Packed
end
end Astra.Finite
