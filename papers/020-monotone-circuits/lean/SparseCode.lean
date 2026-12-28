import SparseRep

/-! A code for all replacements of a chosen set of positions. A set of
size k has prior cost b k. At most 2^(rk) old arrays map to a specified
new one. This proves the common-restriction cost by a finite sum. -/
noncomputable section
namespace Sparse
open Finset
open Real (exp log)
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}

def reconstruct (T : Finset V) (x y : ArrayOn V r) : ArrayOn V r :=
  fun i => x i \ T ∪ y i

def choices (T : Finset V) (r : ℕ) :=
  Fintype.piFinset (fun _ : Fin r => T.powerset)

def fee (b : ℝ) (r : ℕ) := b + r * log 2

def decoder (b : ℝ) (m : Finset V → ℝ) (Z : ArrayOn V r → ℝ)
    (x : ArrayOn V r) :=
  ∑ T : Finset V, exp (-fee b r * T.card) *
    ∑ y ∈ choices T r, iid m (reconstruct T x y) * Z (reconstruct T x y)

omit [Fintype V] [DecidableEq V] in
theorem choices_size (T : Finset V) (r : ℕ) : (choices T r).card = 2^(r*T.card) := by
  simp [choices, Fintype.card_piFinset,card_powerset, ← pow_mul,Nat.mul_comm]

theorem replace_sum (T : Finset V) (G : ArrayOn V r → ℝ) :
    (∑ x, ∑ y ∈ choices T r, G (reconstruct T x y)) =
    ((choices T r).card:ℝ) * ∑ x, G x := by
  let S := (univ : Finset (ArrayOn V r)) ×ˢ choices T r
  let f (z : ArrayOn V r × ArrayOn V r) :=
    (reconstruct T z.1 z.2, fun i => z.1 i ∩ T)
  have he (z : ArrayOn V r × ArrayOn V r) : f z ∈ S := by
    refine mem_product.mpr ⟨mem_univ _,?_⟩
    exact Fintype.mem_piFinset.mpr fun _ => mem_powerset.mpr inter_subset_right
  have hh (z : ArrayOn V r × ArrayOn V r) (hz : z ∈ S) : f (f z) = z := by
    have hs (i) := mem_powerset.mp (Fintype.mem_piFinset.mp (mem_product.mp hz).2 i)
    apply Prod.ext
    · funext i; ext v
      simp only [f,reconstruct,mem_union,mem_sdiff,mem_inter]
      have h := @hs i v
      tauto
    · funext i; ext v
      simp only [f,reconstruct,mem_union,mem_sdiff,mem_inter]
      have h := @hs i v
      tauto
  have hk : (∑ z ∈ S, G (f z).1) = ∑ z ∈ S, G z.1 :=
    sum_bij' (fun z _ => f z) (fun z _ => f z) (fun z _ => he z) (fun z _ => he z)
      hh hh (fun _ _ => rfl)
  unfold S at hk
  rw [sum_product,sum_product] at hk
  simpa only [f,sum_const,nsmul_eq_mul,← mul_sum] using hk

theorem decoder_total (b : ℝ) (m : Finset V → ℝ) (Z : ArrayOn V r → ℝ) :
    (∑ x, decoder b m Z x) =
    (exp (-b)+1)^Fintype.card V * (∑ x, iid m x * Z x) := by
  unfold decoder
  rw [sum_comm]
  have hh (T : Finset V) :
      exp (-fee b r * T.card) * ((choices T r).card:ℝ) = exp (-b)^T.card := by
    rw [choices_size,Nat.cast_pow,Nat.cast_ofNat,← Real.exp_nat_mul,
      ← Real.exp_log (by norm_num : (0:ℝ) < 2),← Real.exp_nat_mul,← Real.exp_add]
    unfold fee
    congr 1
    push_cast
    ring
  have he : (exp (-b)+1)^Fintype.card V = ∑ T : Finset V, exp (-b)^T.card := by
    simpa using (Frag.binom (univ : Finset V) (exp (-b)) 1).symm
  rw [he,sum_mul]
  refine sum_congr rfl fun T _ => ?_
  rw [← mul_sum,replace_sum T (fun x => iid m x * Z x),← mul_assoc,hh]

theorem decoder_bound (b : ℝ) {m : Finset V → ℝ} (hm : ∀ i, 0 ≤ m i)
    {Z : ArrayOn V r → ℝ} (hZ : ∀ x, 0 < Z x) (x : ArrayOn V r)
    (T : Finset V) (y : ArrayOn V r) (hy : ∀ i, y i ⊆ T) :
    exp (-fee b r * T.card) *
      (iid m (reconstruct T x y) * Z (reconstruct T x y)) ≤ decoder b m Z x := by
  have hn (w : ArrayOn V r) : 0 ≤ iid m w * Z w :=
    mul_nonneg (prod_nonneg fun _ _ => hm _) (hZ _).le
  have he : y ∈ choices T r := Fintype.mem_piFinset.mpr fun i => mem_powerset.mpr (hy i)
  apply le_trans _ (single_le_sum (f:=fun T => exp (-fee b r * T.card) *
    ∑ y ∈ choices T r, iid m (reconstruct T x y) * Z (reconstruct T x y))
    (fun _ _ => mul_nonneg (Real.exp_pos _).le (sum_nonneg fun _ _ => hn _)) (mem_univ T))
  exact mul_le_mul_of_nonneg_left (single_le_sum (fun _ _ => hn _) he) (Real.exp_pos _).le

theorem decoder_pos (b : ℝ) {m : Finset V → ℝ} (hm : ∀ i, 0 ≤ m i) (hs : ∑ i, m i = 1)
    {Z : ArrayOn V r → ℝ} (hZ : ∀ x, 0 < Z x) (x : ArrayOn V r) : 0 < decoder b m Z x := by
  obtain ⟨z,hz⟩ : ∃ z, 0 < m z := by
    by_contra! h
    linarith [sum_nonpos (s:=univ) (fun i _ => h i)]
  refine lt_of_lt_of_le ?_ (decoder_bound b hm hZ x univ (fun _ => z) (by simp))
  refine mul_pos (Real.exp_pos _) (mul_pos (prod_pos fun i _ => ?_) (hZ _))
  simpa [reconstruct,sdiff_eq_empty_iff_subset.mpr (subset_univ (x i))] using hz

end Sparse
