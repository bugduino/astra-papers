import SparseCode

/-! Sharing the bits on a fixed set. Swapping the bits of two independent
masks preserves their law. Forcing a subset uses the planting identity. -/
noncomputable section
namespace Sparse
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {p t : ℝ} {r : ℕ}

def splice (T x w : Finset V) := x \ T ∪ (T ∩ w)

def share (T : Finset V) (x : ArrayOn V r) (w : Finset V) : ArrayOn V r :=
  fun i => splice T (x i) w

omit [Fintype V] in
theorem splice_twice (T x w : Finset V) :
    splice T (splice T x w) (splice T w x) = x := by
  ext i; simp only [splice,mem_union,mem_sdiff,mem_inter]; tauto

omit [Fintype V] in
theorem splice_card (T x w : Finset V) :
    (splice T x w).card = x.card - (T ∩ x).card + (T ∩ w).card := by
  have hd : Disjoint (x \ T) (T ∩ w) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_inter.mp h').1
  unfold splice
  rw [card_union_of_disjoint hd]
  have he : x \ T = x \ (T ∩ x) := by ext; simp
  rw [he,card_sdiff inter_subset_right]

theorem splice_prod (t : ℝ) (T x w : Finset V) :
    Frag.ber t (splice T x w) * Frag.ber t (splice T w x) =
    Frag.ber t x * Frag.ber t w := by
  have hn := card_le_univ (splice T x w)
  have hn' := card_le_univ (splice T w x)
  have he : (splice T x w).card + (splice T w x).card = x.card + w.card := by
    rw [splice_card,splice_card]
    have h := card_le_card (inter_subset_right : T ∩ x ⊆ x)
    have h' := card_le_card (inter_subset_right : T ∩ w ⊆ w)
    omega
  have hx := card_le_univ x
  have hw := card_le_univ w
  unfold Frag.ber
  rw [mul_mul_mul_comm,mul_mul_mul_comm (t^x.card),← pow_add,← pow_add,
      ← pow_add,← pow_add,he]
  congr 2
  omega

theorem splice_mean (t : ℝ) (T K : Finset V) (ht : T ⊆ K) (F : Finset V → ℝ) :
    (∑ w, Frag.ber t w * thin t K (fun x => F (splice T x w))) = thin t K F := by
  let f (z : Finset V × Finset V) := (splice T z.1 z.2,splice T z.2 z.1)
  have hh (z) : f (f z) = z := Prod.ext (splice_twice _ _ _) (splice_twice _ _ _)
  have he (z : Finset V × Finset V) : splice T (K ∩ z.2) z.1 = K ∩ (f z).2 := by
    ext i
    have hi := @ht i
    simp only [splice,f,mem_union,mem_inter,mem_sdiff]
    tauto
  let G (z : Finset V × Finset V) := Frag.ber t z.1 * (Frag.ber t z.2 * F (K ∩ z.2))
  calc
    _ = ∑ z, G (f z) := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun w _ => ?_
      unfold thin
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      have he' : splice T (K ∩ x) w = K ∩ (f (w,x)).2 := he (w,x)
      simp only [he']
      unfold G
      rw [← mul_assoc,← mul_assoc,← splice_prod t T w x]
    _ = ∑ z, G z := sum_bij' (fun z _ => f z) (fun z _ => f z) (fun _ _ => mem_univ _)
          (fun _ _ => mem_univ _) (fun z _ => hh z) (fun z _ => hh z) (fun _ _ => rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [G,← mul_sum,← sum_mul,Frag.ber_sum,one_mul,thin]

theorem force_set (ht : 0 < t) (H : Finset V) (F : Finset V → ℝ) :
    (∑ w, Frag.ber t w * if H ⊆ w then F w else 0) =
      t^H.card * ∑ w, Frag.ber t w * F (w ∪ H) := by
  rw [Frag.plant ht H F,mul_sum]
  refine sum_congr rfl fun w _ => ?_
  by_cases h : H ⊆ w
  · simp [Frag.like,h]
    field_simp
  · simp [Frag.like,h]

theorem forced_mean (ht : 0 < t) (T K H : Finset V) (hT : T ⊆ K) (hh : H ⊆ T)
    (F : Finset V → ℝ) :
    (∑ w, Frag.ber t w * if H ⊆ w then thin t K (fun x => F (splice T x w)) else 0) =
      t^H.card * thin t K (fun x => F (x ∪ H)) := by
  rw [force_set ht H (fun w => thin t K (fun x => F (splice T x w))),
    ← splice_mean t T K hT (fun x => F (x ∪ H))]
  have he (w x : Finset V) : splice T x (w ∪ H) = splice T x w ∪ H := by
    unfold splice
    rw [inter_union_distrib_left,inter_eq_right.mpr hh,union_assoc]
  simp_rw [he]

end Sparse
