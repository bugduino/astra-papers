import Multiplicity
import Transfer

namespace Astra
noncomputable section
open Classical Finset Module Submodule Polynomial Matrix
variable {K L : Type} [Field K] [Fintype L] {k t : ℕ}

lemma sum_roots (P : K[X]) (a : L → K) (hi : Function.Injective a) :
    (∑ i, P.rootMultiplicity (a i)) ≤ P.natDegree := by
  simp_rw [← Polynomial.count_roots]
  rw [← sum_image (f:=fun z => P.roots.count z) hi.injOn]
  let S := univ.image a ∪ P.roots.toFinset
  calc
    _ ≤ ∑ z ∈ S, P.roots.count z := sum_le_sum_of_subset_of_nonneg
      subset_union_left (fun _ _ _ => Nat.zero_le _)
    _ = P.roots.card := Multiset.sum_count_eq_card (fun z hz =>
      mem_union_right _ (Multiset.mem_toFinset.mpr hz))
    _ ≤ _ := Polynomial.card_roots' _

def foldBlock (γ : K) (s : ℕ) (k t : ℕ) :
    (Fin t → K) →ₗ[K] (Fin (2*k) → K) where
  toFun x i := ∑ r : Fin t, γ^((s+i.val)*r.val) * x r
  map_add' x y := by ext; simp [mul_add,sum_add_distrib]
  map_smul' c x := by ext; simp [mul_sum,mul_left_comm]

def slice (j : Fin k) : (Fin (2*k) → K) →ₗ[K] (Fin k → K) where
  toFun x i := x ⟨j.val + i.val,by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma window_rank (γ : K) {U : Submodule K (Fin t → K)}
    (v : Fin k → Fin t → K) (d : Fin k → Fin t) (hv : ∀ i, v i ∈ U)
    (s : ℕ) (j : Fin k) :
    ((folded γ v d).map (evalRingHom (γ^(s+j.val)))).rank ≤
      finrank K (U.map (foldBlock γ s k t)) := by
  rw [rank_eq_finrank_span_row]
  let W := U.map (foldBlock γ s k t)
  refine le_trans (finrank_mono (show _ ≤ W.map (slice j) from ?_)) (finrank_map_le _ _)
  apply span_le.mpr
  rintro _ ⟨a,rfl⟩
  let c := (γ^(s+j.val))^(t-(d a).val)
  refine ⟨c • foldBlock γ s k t (v a),W.smul_mem c ⟨_,hv a,rfl⟩,?_⟩
  ext i
  change c * (∑ r : Fin t, γ^((s+(j.val+i.val))*r.val) * v a r) =
    (folded γ v d a i).eval (γ^(s+j.val))
  rw [folded_eval,Nat.add_assoc]

/-- k windows per block suffice. Shifting the powers to align the
leading coefficients costs at most one unit in the final weak inequality. -/
theorem folded_rank {γ : K} (hg : Function.Injective (fun j : Fin t => γ ^ j.val))
    (hk : 0 < k) (s : L → ℕ)
    (hi : Function.Injective (fun a : L × Fin k => γ^(s a.1 + a.2.val)))
    (U : Submodule K (Fin t → K)) (hu : finrank K U = k) :
    Fintype.card L * k ≤ (∑ i, finrank K (U.map (foldBlock γ (s i) k t))) + t := by
  obtain ⟨v,d,hd,hv⟩ := echelon U hu.ge
  let P := (folded γ v d).det
  have hn : P ≠ 0 := folded_ne_zero hg hd (fun i => (hv i).2)
  have hdeg : P.natDegree ≤ k*t := det_degree _ (folded_degree _ fun i => (hv i).2)
  let r (i : L) := finrank K (U.map (foldBlock γ (s i) k t))
  let a := fun x : L × Fin k => γ^(s x.1 + x.2.val)
  have hbound (x : L × Fin k) : k ≤ r x.1 + P.rootMultiplicity (a x) :=
    (root_rank _ hn (a x)).trans (Nat.add_le_add_right
      (window_rank γ v d (fun i => (hv i).1) (s x.1) x.2) _)
  have hsum := sum_le_sum (s:=univ) (fun x _ => hbound x)
  rw [sum_add_distrib] at hsum
  have hroots := (sum_roots P a hi).trans hdeg
  have hr : (∑ x : L × Fin k, r x.1) = (∑ i, r i) * k := by
    rw [Fintype.sum_prod_type,Finset.sum_mul]
    simp [Nat.mul_comm]
  rw [hr,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,smul_eq_mul] at hsum
  apply Nat.le_of_mul_le_mul_right _ hk
  rw [Nat.add_mul,Nat.mul_comm t k]
  exact hsum.trans (Nat.add_le_add_left hroots _)

/-- The integer arrays need only realize these field evaluations modulo p. -/
theorem integer_folded_rank (A : L → Fin (2*k) → Fin t → ℤ)
    {p : ℕ} (hp : p.Prime) (hk : 0 < k) (s : L → ℕ)
    (hs : ∀ (E : Type) [Field E] [CharP E p], ∃ γ : E,
      Function.Injective (fun j : Fin t => γ ^ j.val) ∧
      Function.Injective (fun x : L × Fin k => γ^(s x.1 + x.2.val)) ∧
      ∀ i, action E (A i) = foldBlock γ (s i) k t) :
    RankSum ℝ A k (Fintype.card L * k - t) := by
  apply rank_transfer A hp
  intro E _ _
  obtain ⟨γ,hg,hi,ha⟩ := hs E
  intro U hu
  refine Nat.sub_le_iff_le_add.mpr (le_trans (folded_rank hg hk s hi U hu) (Nat.add_le_add_right (le_of_eq ?_) _))
  apply sum_congr rfl; intro l _; rw [ha l]

#print axioms integer_folded_rank
end
end Astra
