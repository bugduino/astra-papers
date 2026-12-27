import Agreement.Incidence
import Agreement.Density

namespace Agreement
noncomputable section
open Finset Module
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {n r : ℕ}

theorem inv_term [Fintype (Arrows F r n)] (T : Submodule F (Col F n)) (t : ℕ) :
    #{C : Arrows F r n | Function.Injective C ∧ finrank F (T.comap C) = t} *
    Fintype.card F ^ (n*t) ≤ 4 * Fintype.card F ^ (r*n + r*finrank F T) := by
  let S := univ.filter (fun C : Arrows F r n => Function.Injective C ∧ finrank F (T.comap C) = t)
  rcases S.eq_empty_or_nonempty with h|⟨C,hC⟩
  · change S.card * _ ≤ _
    rw [h,card_empty,zero_mul]
    exact Nat.zero_le _
  obtain ⟨hi,ht⟩ := (mem_filter.mp hC).2
  have tr : t ≤ r := by simpa only [ht,dimCol] using (T.comap C).finrank_le
  have td : t ≤ finrank F T := by
    let L := (C.domRestrict (T.comap C)).codRestrict T (fun x => x.property)
    have inj : Function.Injective L := fun _ _ he => Subtype.ext (hi (congrArg Subtype.val he))
    rw [← ht]
    exact LinearMap.finrank_le_finrank_of_injective inj
  let q := Fintype.card F
  have hc : S.card ≤ #{C : Arrows F r n | t ≤ finrank F (T.comap C)} := by
    apply card_le_card
    exact fun D hD => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hD).2.2.ge⟩
  have h := (Nat.mul_le_mul_right _ hc).trans (inverse_count (t:=t) T)
  have ex : r*t + t*finrank F T + (r-t)*n + n*t ≤ r*n + r*finrank F T + t*t := by
    zify [tr]
    nlinarith only [mul_nonneg (sub_nonneg.mpr (show (t:ℤ) ≤ r by exact_mod_cast tr))
      (sub_nonneg.mpr (show (t:ℤ) ≤ finrank F T by exact_mod_cast td))]
  apply le_of_mul_le_mul_right _ (show 0 < q^(t*t) from pow_pos Fintype.card_pos _)
  rw [mul_right_comm _ _ (q^(t*t)), mul_assoc 4, ← pow_add]
  refine (Nat.mul_le_mul_right (q^(n*t)) h).trans ?_
  rw [mul_assoc, ← pow_add]
  exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (Fintype.card_pos) ex)

/-- A finite exponential moment. Restricting to injections is essential
to the dimension comparison t ≤ dim T at the smallest fields. -/
theorem inverse_moment [Fintype (Arrows F r n)] (T : Submodule F (Col F n)) :
    (∑ C ∈ univ.filter (fun C : Arrows F r n => Function.Injective C),
        Fintype.card F ^ (n * finrank F (T.comap C))) ≤
      (r+1)*(4 * Fintype.card F ^ (r*n + r*finrank F T)) := by
  let S := univ.filter (fun C : Arrows F r n => Function.Injective C)
  let q := Fintype.card F
  calc
    _ = ∑ C ∈ S, ∑ t ∈ range (r+1), if finrank F (T.comap C) = t then q^(n*t) else 0 := by
      apply sum_congr rfl
      intro C _
      have h : finrank F (T.comap C) ≤ r := by simpa only [dimCol] using (T.comap C).finrank_le
      simp [q, Nat.lt_succ_of_le h]
    _ = ∑ t ∈ range (r+1), ∑ C ∈ S, if finrank F (T.comap C) = t then q^(n*t) else 0 := sum_comm
    _ ≤ ∑ _t ∈ range (r+1), 4*q^(r*n+r*finrank F T) := by
      apply sum_le_sum
      intro t _
      simp only [← sum_filter,S,filter_filter,sum_const,smul_eq_mul]
      exact inv_term T t
    _ = _ := by rw [sum_const,card_range,smul_eq_mul]
end
end Agreement
