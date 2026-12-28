import SparsePartition
/-! Product arrays, the extra mask, and determining the glued union law
by its containment probabilities. -/
noncomputable section
namespace Sparse
open Finset
variable {V Ω : Type*} [Fintype V] [DecidableEq V] {p t d : ℝ} {r : ℕ}

theorem prob_subset (hp : 0 < p) (h1 : p < 1) (s : Finset V) :
    (∑ x, if x ⊆ s then Frag.ber p x else 0) = (1-p)^(univ \ s).card := by
  classical
  have hh (x : Finset V) : cylinder id ∅ (univ \ s) x ↔ x ⊆ s := by
    simp only [cylinder,id_eq,empty_subset,true_and,disjoint_left,mem_sdiff,mem_univ,true_and]
    exact ⟨fun h i hi => by by_contra hn; exact h hn hi,fun h _ h' hi => h' (h hi)⟩
  have h := product_cyl hp h1 ∅ (univ \ s) (by simp)
  rw [product_prob] at h
  simp only [hh,card_empty,pow_zero,one_mul] at h
  exact h

omit [DecidableEq V] in
theorem iid_one (m : Finset V → ℝ) (i : Fin r) (F : Finset V → ℝ) :
    (∑ x : ArrayOn V r, iid m x * F (x i)) =
      (∑ z, m z * F z) * (∑ z, m z)^(r-1) := by
  let G (j : Fin r) (z : Finset V) := m z * if j = i then F z else 1
  have hh (x : ArrayOn V r) : iid m x * F (x i) = ∏ j, G j (x j) := by
    unfold G iid
    rw [prod_mul_distrib,Finset.prod_ite_eq',if_pos (mem_univ i)]
  simp_rw [hh]
  rw [← Fintype.prod_sum G,← mul_prod_erase _ _ (mem_univ i)]
  congr 1
  · simp [G]
  · have he (j) (hj : j ∈ univ.erase i) : (∑ z, G j z) = ∑ z, m z := by
      simp [G,(mem_erase.mp hj).1]
    rw [prod_congr rfl he,prod_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]

def joined (x : ArrayOn V r) (w : Finset V) := w ∪ univ.biUnion x

theorem joined_le (hp : 0 < p) (h1 : p < 1) (hd : 0 < d) (hd1 : d < 1)
    (i : Fin r) (s : Finset V) (F : Finset V → ℝ) :
    (∑ x : ArrayOn V r, iid (Frag.ber p) x * ∑ w, Frag.ber d w *
      (if joined x w ⊆ s then F (x i) else 0)) =
    (∑ z, Frag.ber p z * (if z ⊆ s then F z else 0)) *
      ((1-d)*(1-p)^(r-1))^(univ \ s).card := by
  let m := fun z : Finset V => if z ⊆ s then Frag.ber p z else 0
  have he (x : ArrayOn V r) :
      iid (Frag.ber p) x * (∑ w, Frag.ber d w * if joined x w ⊆ s then F (x i) else 0) =
      (1-d)^(univ \ s).card * (iid m x * F (x i)) := by
    have hh : iid m x = iid (Frag.ber p) x * if ∀ j, x j ⊆ s then 1 else 0 := by
      have h' (z) : m z = Frag.ber p z * if z ⊆ s then 1 else 0 := by simp [m,mul_ite]
      simp only [iid,h',prod_mul_distrib,prod_boole,mem_univ,forall_const]
    rw [hh]
    by_cases h : ∀ j, x j ⊆ s
    · have h' (w) : joined x w ⊆ s ↔ w ⊆ s := by simp [joined,union_subset_iff,biUnion_subset,h]
      rw [if_pos h,mul_one]
      simp_rw [h']
      rw [← prob_subset hd hd1]
      simp only [sum_mul,mul_sum,ite_mul,mul_ite,mul_zero,zero_mul]
      exact sum_congr rfl fun w _ => by split <;> ring
    · have h' (w) : ¬joined x w ⊆ s := fun hs =>
        h (fun j => (biUnion_subset.mp (union_subset_iff.mp hs).2) j (mem_univ _))
      simp [h',h]
  simp_rw [he]
  rw [← mul_sum,iid_one]
  have hm : ∑ z, m z = (1-p)^(univ \ s).card := prob_subset hp h1 s
  rw [hm,mul_pow,← pow_mul,← pow_mul (1-p),Nat.mul_comm (univ \ s).card]
  simp only [m,ite_mul,mul_ite,mul_zero,zero_mul]
  ring

theorem extra_exists (hp : 0 < p) (h1 : p < 1) (ht : 0 < t) (ht1 : t < 1)
    (hr : 0 < r) (h : (r:ℝ)*t < 1) :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧ (1-d)*(1-p*t)^(r-1) = 1-remain p t := by
  let b := (1-p*t)^r
  have ha := sub_pos.mpr (rate_prod hp h1 ht ht1).2
  have hb : 0 < b := pow_pos ha _
  have hh : 1-p < b := by
    unfold b
    rw [sub_eq_add_neg 1 (p*t)]
    have hpt := (rate_prod hp h1 ht ht1).2
    exact lt_of_lt_of_le (by nlinarith [mul_lt_mul_of_pos_left h hp])
      (one_add_mul_le_pow (by linarith : -2 ≤ -(p*t)) _)
  refine ⟨1-(1-p)/b,sub_pos.mpr ((div_lt_one hb).mpr hh),sub_lt_self _
    (div_pos (sub_pos.mpr h1) hb),?_⟩
  rw [sub_sub_cancel]
  have he : b = (1-p*t)^(r-1)*(1-p*t) := by rw [← pow_succ,Nat.sub_add_cancel hr]
  rw [he,remain]
  field_simp
  ring

omit [Fintype V] in
theorem below_unique (X Y : Finset V → ℝ)
    (h : ∀ s : Finset V, ∑ x ∈ s.powerset, X x = ∑ x ∈ s.powerset, Y x) (s) :
    X s = Y s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have hs := h s
    have hm : s ∈ s.powerset := mem_powerset.mpr (Subset.refl _)
    rw [← add_sum_erase _ _ hm,← add_sum_erase _ Y hm] at hs
    have he : ∑ x ∈ s.powerset.erase s, X x = ∑ x ∈ s.powerset.erase s, Y x := by
      refine sum_congr rfl fun x hx => ih x ?_
      exact Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp (mem_erase.mp hx).2,(mem_erase.mp hx).1⟩
    rw [he] at hs
    exact add_right_cancel hs

end Sparse
