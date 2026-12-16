import Cover

/-!
Coloring families for a block, with a concrete bound on their cardinality.
Choose the smallest r with (b+1)^r ≥ 2^b. A digit records the number of
occurrences of its variable in the corresponding monomial.
-/
namespace Hazard.Recolor
noncomputable section
open Classical Finset

variable {b : ℕ}

def word : (r : ℕ) → (Fin r → Fin (b+1)) → List (Fin r)
  | 0, _ => []
  | r+1, v => List.replicate (v 0).val 0 ++
      (word r (fun i => v i.succ)).map Fin.succ

theorem word_len (r : ℕ) (v : Fin r → Fin (b+1)) : (word r v).length ≤ r*b := by
  induction r with
  | zero => simp [word]
  | succ r ih =>
    rw [word,List.length_append,List.length_replicate,List.length_map,Nat.succ_mul]
    have := ih (fun i => v i.succ)
    have := (v 0).isLt
    omega

theorem word_count (r : ℕ) (v : Fin r → Fin (b+1)) (i : Fin r) :
    (word r v).count i = (v i).val := by
  induction r with
  | zero => exact Fin.elim0 i
  | succ r ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · have h : ((word r (fun a => v a.succ)).map Fin.succ).count 0 = 0 := by
        rw [List.count_eq_zero]
        simp
      simp [word,List.count_append,h]
    · rw [word,List.count_append,List.count_map_of_injective _ _ (Fin.succ_injective _)]
      simp [List.count_replicate, ih (fun a => v a.succ) j, Ne.symm (Fin.succ_ne_zero j)]

theorem exp_count {r} (l : List (Fin r)) (i : Fin r) : exponents l i = l.count i := by
  induction l with
  | nil => simp [exponents]
  | cons x l ih =>
    by_cases h : x = i
    · subst x
      simp [exponents,ih,Nat.add_comm]
    · simp [exponents,Finsupp.single_apply,h,Ne.symm h,ih,List.count_cons]

theorem word_injective (b r : ℕ) :
    Function.Injective (fun v : Fin r → Fin (b+1) => exponents (word r v)) := by
  intro v u h
  funext i
  apply Fin.ext
  simpa only [exp_count,word_count] using DFunLike.congr_fun h i

theorem slots (hb : 1 ≤ b) :
    ∃ r ≤ b, 2^b ≤ (b+1)^r ∧ (b+1)^r ≤ 2^(2*b) := by
  have large := Nat.pow_le_pow_left (by omega : 2 ≤ b+1) b
  have ex : ∃ r : ℕ, 2^b ≤ (b+1)^r := ⟨b,large⟩
  refine ⟨Nat.find ex,Nat.find_min' ex large,Nat.find_spec ex,?_⟩
  cases e : Nat.find ex with
  | zero => rw [pow_zero]; exact Nat.one_le_pow _ _ (by decide)
  | succ r =>
    have prev : (b+1)^r < 2^b := lt_of_not_ge (Nat.find_min ex (by omega))
    rw [pow_succ,two_mul,pow_add]
    exact Nat.mul_le_mul prev.le (Nat.lt_two_pow_self (n := b))

theorem point_bound {r q : ℕ} (hb : 1 ≤ b) (hq : q ≤ 32*b^5)
    (hr : (b+1)^r ≤ 2^(2*b)) : q^r ≤ 2^(20*b) := by
  have h : q ≤ (b+1)^10 := by
    rw [show (10:ℕ) = 5+5 by decide, pow_add]
    exact hq.trans (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 2 ≤ b+1) 5)
      (Nat.pow_le_pow_left (by omega) _))
  apply (Nat.pow_le_pow_left h r).trans
  rw [← pow_mul, Nat.mul_comm 10, pow_mul, show 20*b = (2*b)*10 by ring,pow_mul 2]
  exact Nat.pow_le_pow_left hr _

theorem maps_bound {q : ℕ} (hb : 1 ≤ b) (hq : q ≤ 32*b^5) :
    (3*q+1)*3^(2*b)+1 ≤ 2^(17*b) := by
  have hp := Nat.lt_two_pow_self (n := b)
  have he : b^5 ≤ 2^(5*b) := by
    rw [Nat.mul_comm 5, pow_mul]
    exact Nat.pow_le_pow_left hp.le _
  have ep : 0 < 2^(5*b) := by positivity
  have em : 3*q+1 ≤ 2^(7+5*b) := by
    rw [pow_add]
    omega
  have e3 : 3^(2*b) ≤ 2^(4*b) := by
    rw [show 4*b = 2*(2*b) by ring, pow_mul 2]
    exact Nat.pow_le_pow_left (by decide : (3:ℕ) ≤ 2^2) _
  have h := Nat.mul_le_mul em e3
  rw [← pow_add] at h
  have t := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show (7+5*b+4*b)+1 ≤ 17*b by omega)
  rw [pow_succ] at t
  have : 0 < 2^(7+5*b+4*b) := by positivity
  omega

/-- The palette is fixed before the slots, the marked position or the
requested owner are known. Any unmarked positions may repeat. -/
theorem color_family (K P : Type) [Field K] [Fintype K] [Fintype P]
    (hb : 1 ≤ b) (lo : 16*b^5 < Fintype.card K) (hi : Fintype.card K ≤ 32*b^5)
    (size : Fintype.card P ≤ 2^(2^b)) :
    ∃ C : Finset (P → Color), C.card ≤ 2^(37*b) ∧ (fun _ => Color.U) ∈ C ∧
      ∀ (I : Type) [Fintype I], Fintype.card I ≤ 2*b →
        ∀ (slot : I → P) (m : I), (∀ i, i ≠ m → slot i ≠ slot m) →
          ∀ old ∈ C, ∀ owner : Color,
            ∃ new ∈ C, new (slot m) = owner ∧ ∀ i, i ≠ m → new (slot i) = old (slot i) := by
  obtain ⟨r,rb,low,high⟩ := slots hb
  obtain ⟨F,u,bound,cov⟩ := small_cover K b
  have n : Fintype.card (Fin (2^b)) ≤ Fintype.card (Fin r → Fin (b+1)) := by
    simpa [Fintype.card_fun] using low
  obtain ⟨v⟩ := Function.Embedding.nonempty_of_card_le n
  let terms := fun s => word r (v s)
  have length (s) : (terms s).length ≤ b^2 :=
    (word_len _ _).trans (by rw [sq]; exact Nat.mul_le_mul_right _ rb)
  have inj : Function.Injective (fun i => exponents (terms i)) :=
    (word_injective b r).comp v.injective
  obtain ⟨bits⟩ := Function.Embedding.nonempty_of_card_le
    (by simpa using size : Fintype.card P ≤ Fintype.card (Finset (Fin (2^b))))
  let color (pair : (Fin r → K) × ↥F) (p : P) :=
    pair.2.val (atPoint (encode terms (bits p)) pair.1)
  refine ⟨univ.image color,?_,?_,?_⟩
  · apply card_image_le.trans
    rw [card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,
      show 37*b = 20*b + 17*b by ring,pow_add]
    exact Nat.mul_le_mul (point_bound hb hi high) (bound.trans (maps_bound hb hi))
  · exact mem_image.mpr ⟨(fun _ => 0,⟨_,u⟩),mem_univ _,rfl⟩
  · intro I inst limit slot m unique old hold owner
    obtain ⟨⟨z,j⟩,_,rfl⟩ := mem_image.mp hold
    obtain ⟨w,i,marked,rest⟩ := bit_recolor lo limit terms length inj bits bits.injective
      slot m unique _ cov j z owner
    exact ⟨_,mem_image.mpr ⟨(w,i),mem_univ _,rfl⟩,marked,rest⟩

#print axioms slots
#print axioms point_bound
#print axioms maps_bound
#print axioms color_family

end
end Hazard.Recolor
