import PortMixing

namespace Astra.Walk
noncomputable section
open Classical Finset
variable {I P : Type} [Fintype I] [Fintype P]
    {n : ℕ} {G : Net I P}

def piece {X J K : Type} [Fintype K] (e : X ≃ J × K) (S : Finset X) (i : J) :=
  univ.filter fun p => e.symm (i,p) ∈ S

def block (G : Net I P) (S : Finset (Path I P n)) (j : Fin (n+1)) (i : I) :=
  piece (stage G n j) S i

lemma piece_sum {X J K : Type} [Fintype X] [Fintype J] [Fintype K] (e : X ≃ J × K)
    (S : Finset X) (f : X → ℕ) :
    ∑ i, ∑ p ∈ piece e S i, f (e.symm (i,p)) = ∑ x ∈ S, f x := by
  let k := fun x => if x ∈ S then f x else 0
  have ht := Equiv.sum_comp e.symm k
  rw [Fintype.sum_prod_type] at ht
  simpa [k,piece,← sum_filter] using ht

lemma tally (G : Net I P) (S : Finset (Path I P n)) (j : Fin (n+1))
    (f : Path I P n → ℕ) :
    ∑ i, ∑ p ∈ block G S j i, f ((stage G n j).symm (i,p)) = ∑ x ∈ S, f x := piece_sum (stage G n j) S f

lemma mass_total (G : Net I P) (S : Finset (Path I P n)) (j : Fin (n+1)) :
    ∑ i, (block G S j i).card = S.card := by
  simpa using tally G S j (fun _ => 1)

def heavy (G : Net I P) (S : Finset (Path I P n)) (j : Fin (n+1)) :=
  univ.filter fun i => Fintype.card (Fin n → P) < 2^62*(block G S j i).card

lemma few (G : Net I P) (S : Finset (Path I P n)) (j : Fin (n+1)) :
    (heavy G S j).card * Fintype.card (Fin n → P) ≤ 2^62*S.card := by
  have e : ∑ _i ∈ heavy G S j, Fintype.card (Fin n → P) ≤
      ∑ i ∈ heavy G S j, 2^62*(block G S j i).card :=
    sum_le_sum fun i hi => (mem_filter.mp hi).2.le
  rw [sum_const,smul_eq_mul] at e
  refine e.trans ?_
  rw [← mul_sum,← mass_total G S j]
  exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ _))

variable [Nonempty I] [Nonempty P]
lemma few_av (G : Net I P) (S : Finset (Path I P n)) (j : Fin (n+1)) :
    av (flag (heavy G S j)) ≤ 2^62*av (flag S) := by
  rw [mass,mass,Fintype.card_prod,Nat.cast_mul,← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity),← mul_assoc,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast few G S j) (by positivity)

def visits (G : Net I P) (S : Finset (Path I P n)) (j : Fin (n+1)) :=
  univ.filter fun x => site G j x ∈ heavy G S j

lemma pair_few (b : Gap G (1/2^80)) (S : Finset (Path I P n))
    (hs : 2^134*S.card ≤ Fintype.card (Path I P n)) (i j : Fin (n+1)) (lt : i < j) :
    500*((visits G S i) ∩ (visits G S j)).card ≤ S.card := by
  have ht := pair_mix b (by positivity) _ _ (few_av G S i) (few_av G S j) i j lt
  have e : (fun x : Path I P n => flag (heavy G S i) (site G i x)*flag (heavy G S j) (site G j x)) =
      flag (visits G S i ∩ visits G S j) := by
    funext x; simp [visits,flag]; split_ifs <;> simp_all
  rw [e] at ht
  have low : 0 ≤ av (flag S) := by rw [mass]; positivity
  have hi : 2^134*av (flag S) ≤ 1 := by
    rw [mass,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast hs
  have ln : 500 * av (flag (visits G S i ∩ visits G S j)) ≤ av (flag S) := by
    linarith only [ht,low,mul_le_mul_of_nonneg_right hi low]
  rw [mass,mass,← mul_div_assoc,div_le_div_iff_of_pos_right (by positivity)] at ln
  exact_mod_cast ln

#print axioms pair_few
end
end Astra.Walk
