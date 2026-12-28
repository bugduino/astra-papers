import FragConvolve
import SparseCore
import SparseThin

/-! A small planted component for an actual conditional mixture. Any
remaining event with probability at least τ provides one such component,
which can then be removed from the event. -/
noncomputable section
namespace Frag.Mixture
open Sparse Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V]
  {p t r N δ τ σ W : ℝ} {u : ℕ}

def size (p : ℝ) (A : Finset (Finset V)) := ∑ x ∈ A, ber p x
def test (p r : ℝ) (A : Finset (Finset V)) (G : Finset V → ℝ) :=
  ∑ x ∈ A, ber p x * ∑ w, ber r w * G (w ∪ x)
def part (A : Finset (Finset V)) (T : Finset V) := A.filter (fun x => T ⊆ x)

lemma restrict_test (hp : 0 < p) (A : Finset (Finset V)) (T : Finset V) (G : Finset V → ℝ) :
    (∑ x ∈ part A T, ber p x * G x) =
      p^T.card * ∑ x, ber p x * (ind (· ∈ A) (x ∪ T) * G (x ∪ T)) := by
  rw [← force hp T (fun x => ind (· ∈ A) x * G x)]
  conv_lhs => rw [← univ_inter (part A T),← filter_mem_eq_inter,sum_filter]
  simp only [part,sum_filter,mem_filter,ind]
  exact sum_congr rfl fun x _ => by by_cases h : x ∈ A <;>
    by_cases h' : T ⊆ x <;> simp [h,h']

lemma size_part (hp : 0 < p) (A : Finset (Finset V)) (T : Finset V) :
    size p (part A T) = p^T.card * planted p (ind (· ∈ A)) T := by
  simpa [size,planted] using restrict_test hp A T (fun _ => 1)

lemma test_part (hp : 0 < p) (A : Finset (Finset V)) (T : Finset V) (G : Finset V → ℝ)
    (P : Law (Finset V)) (ht : 0 < planted p (ind (· ∈ A)) T)
    (hm : ∀ x, P.mass x = ber p x * ind (· ∈ A) (x ∪ T) / planted p (ind (· ∈ A)) T) :
    test p r (part A T) G =
      size p (part A T) * ∑ x, P.mass x * ∑ w, ber r w * G ((w ∪ x) ∪ T) := by
  rw [test,restrict_test hp,size_part hp,mul_assoc]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [union_assoc,hm]
  field_simp
  ring

lemma piece (h : CoreRates p t r N δ τ σ W u) (hn : Fintype.card V ≤ N)
    (A : Finset (Finset V)) (ha : τ ≤ size p A) :
    ∃ T : Finset V, T.card < u ∧ 0 < size p (part A T) ∧
      ∀ G : Finset V → ℝ, (∀ x, 0 ≤ G x ∧ G x ≤ 1) →
        |test p r (part A T) G - size p (part A T) * planted t G T| ≤
          size p (part A T)*σ := by
  let H := ind (· ∈ A)
  have hH (x : Finset V) : 0 ≤ H x ∧ H x ≤ 1 := by unfold H ind; split <;> norm_num
  have hh : τ ≤ ∑ x, ber p x * H x := by
    simpa [H,ind,mul_ite,← sum_filter,size] using ha
  obtain ⟨T,ht,hT,h'⟩ := planting h.hp h.hp1 h.hd h.hτ h.hsize H hH hh
  obtain ⟨P,hm,hcap,hmarg⟩ := planted_bound h.hp h.hp1 h.hd h.hτ H hH T hT h'
  have ht0 := h.hτ.trans_le hT
  have hpos : 0 < size p (part A T) := by
    rw [size_part h.hp]
    exact mul_pos (pow_pos h.hp _) ht0
  refine ⟨T,ht,hpos,?_⟩
  intro G hG
  have hc : 1 ≤ τ⁻¹ := (one_le_inv₀ h.hτ).mpr h.hτ1
  have hd : 0 < 2*δ := mul_pos (by norm_num) (h.hp.trans_le h.hd)
  have hs := smooth_test P h.hp h.hp1 h.ht h.ht1 h.hr h.hr1 h.he h.hN hn hc hcap
    hd hmarg u h.hW h.hwt h.hwp (fun x => G (x ∪ T)) (fun _ => hG _)
  rw [test_part h.hp A T G P ht0 hm,← mul_sub,abs_mul,abs_of_pos hpos]
  apply mul_le_mul_of_nonneg_left _ hpos.le
  rw [abs_sub_comm]
  exact abs_le_of_sq_le_sq (hs.trans h.error) h.hσ.le

end Frag.Mixture
