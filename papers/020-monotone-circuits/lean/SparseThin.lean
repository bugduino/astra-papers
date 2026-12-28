import SparseTilt
/-! Product thinning, independent masks, and the exact reverse channel
conditional on the thinned word. -/
noncomputable section
namespace Sparse
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {p t r : ℝ}

def thin (t : ℝ) (x : Finset V) (F : Finset V → ℝ) :=
  ∑ w, Frag.ber t w * F (x ∩ w)

def remain (p t : ℝ) := p*(1-t)/(1-p*t)

omit [DecidableEq V] in
theorem ber_pos (hp : 0 < p) (h1 : p < 1) (x : Finset V) : 0 < Frag.ber p x :=
  mul_pos (pow_pos hp _) (pow_pos (sub_pos.mpr h1) _)

theorem rate_prod (hp : 0 < p) (hp1 : p < 1) (ht : 0 < t) (ht1 : t < 1) :
    0 < p*t ∧ p*t < 1 :=
  ⟨mul_pos hp ht, (mul_lt_of_lt_one_right hp ht1).trans hp1⟩

theorem remain_bounds (hp : 0 < p) (hp1 : p < 1) (ht : 0 < t) (ht1 : t < 1) :
    0 < remain p t ∧ remain p t < 1 := by
  have hh := sub_pos.mpr (rate_prod hp hp1 ht ht1).2
  exact ⟨div_pos (mul_pos hp (sub_pos.mpr ht1)) hh,
    (div_lt_iff₀ hh).mpr (by linarith)⟩

theorem thin_prob (ht : 0 < t) (ht1 : t < 1) (x u : Finset V) :
    (∑ w, if x ∩ w = u then Frag.ber t w else 0) =
      if u ⊆ x then t^u.card * (1-t)^(x.card-u.card) else 0 := by
  classical
  by_cases hu : u ⊆ x
  · rw [if_pos hu,← card_sdiff hu,← product_cyl ht ht1 _ _ disjoint_sdiff,product_prob]
    refine sum_congr rfl fun w _ => ?_
    have he : x ∩ w = u ↔ cylinder id u (x \ u) w := by
      constructor
      · rintro rfl
        exact ⟨inter_subset_right,disjoint_left.mpr fun i hi hw =>
          (mem_sdiff.mp hi).2 (mem_inter.mpr ⟨(mem_sdiff.mp hi).1,hw⟩)⟩
      · intro h
        exact Subset.antisymm (fun i hi => by
          by_contra hn
          exact disjoint_left.mp h.2 (mem_sdiff.mpr ⟨(mem_inter.mp hi).1,hn⟩)
            (mem_inter.mp hi).2) (subset_inter hu h.1)
    simp [he]
  · have hh (w : Finset V) : x ∩ w ≠ u := fun h =>
      hu (h ▸ (inter_subset_left : x ∩ w ⊆ x))
    simp [hh,hu]

theorem thin_mass (hp : 0 < p) (hp1 : p < 1) (ht : 0 < t) (ht1 : t < 1)
    (x u : Finset V) :
    Frag.ber p x * (∑ w, if x ∩ w = u then Frag.ber t w else 0) =
    Frag.ber (p*t) u * (∑ w, if w ∪ u = x then Frag.ber (remain p t) w else 0) := by
  have hr := remain_bounds hp hp1 ht ht1
  rw [thin_prob ht ht1, (eq_div_iff (pow_ne_zero _ hr.1.ne')).mpr (Frag.plant_eq _ _ _)]
  by_cases hu : u ⊆ x
  · rw [if_pos hu,if_pos hu]
    have hn := card_le_univ x
    have hu' := card_le_card hu
    have hx : (Fintype.card V - u.card) = (Fintype.card V - x.card) + (x.card-u.card) :=
      by omega
    have hrx : Frag.ber (remain p t) x / remain p t ^ u.card =
      remain p t ^ (x.card-u.card) * (1-remain p t)^(Fintype.card V - x.card) := by
      apply (div_eq_iff (pow_ne_zero _ hr.1.ne')).mpr
      rw [mul_right_comm _ _ (remain p t ^ u.card),← pow_add,Nat.sub_add_cancel hu']
      rfl
    rw [hrx]
    have hh := sub_pos.mpr (rate_prod hp hp1 ht ht1).2
    have hr' : 1 - remain p t = (1-p)/(1-p*t) := by
      unfold remain
      field_simp
      ring
    rw [hr']
    unfold Frag.ber remain
    rw [hx,pow_add,mul_pow,div_pow,div_pow,mul_pow,
      show p ^ x.card = p ^ (x.card-u.card) * p ^ u.card by rw [← pow_add,Nat.sub_add_cancel hu']]
    field_simp; ring
  · simp [hu]

theorem posterior (hp : 0 < p) (hp1 : p < 1) (ht : 0 < t) (ht1 : t < 1)
    (F : Finset V → Finset V → ℝ) :
    (∑ x, Frag.ber p x * thin t x (F x)) =
    ∑ u, Frag.ber (p*t) u * (∑ w, Frag.ber (remain p t) w * F (w ∪ u) u) := by
  calc
    _ = ∑ x, ∑ u, Frag.ber p x * (∑ w, if x ∩ w = u then Frag.ber t w else 0) * F x u := by
      refine sum_congr rfl fun x _ => ?_
      simp only [mul_assoc, sum_mul, ite_mul, zero_mul, mul_sum, mul_ite, mul_zero]
      rw [sum_comm (s := (univ : Finset (Finset V)))]
      simp [thin,mul_sum]
    _ = _ := by
      simp_rw [thin_mass hp hp1 ht ht1]
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      simp only [mul_assoc, sum_mul, ite_mul, zero_mul, mul_sum, mul_ite, mul_zero]
      rw [sum_comm]
      simp [thin,mul_sum]

theorem thin_prod (hp : 0 < p) (hp1 : p < 1) (ht : 0 < t) (ht1 : t < 1)
    (F : Finset V → ℝ) :
    (∑ x, Frag.ber p x * thin t x F) = ∑ u, Frag.ber (p*t) u * F u := by
  simpa only [← sum_mul,Frag.ber_sum,one_mul] using
    posterior hp hp1 ht ht1 (fun _ u => F u)

theorem thin_comp (hp : 0 < p) (hp1 : p < 1) (ht : 0 < t) (ht1 : t < 1)
    (x : Finset V) (F : Finset V → ℝ) :
    thin p x (fun y => thin t y F) = thin (p*t) x F := by
  simpa only [thin,inter_assoc] using thin_prod hp hp1 ht ht1 (fun z => F (x ∩ z))

theorem thin_const (t : ℝ) (x : Finset V) (c : ℝ) : thin t x (fun _ => c) = c := by
  simp [thin,← sum_mul,Frag.ber_sum]

theorem thin_mono (ht : 0 < t) (ht1 : t < 1) (x : Finset V) {F G : Finset V → ℝ}
    (h : ∀ s, s ⊆ x → F s ≤ G s) : thin t x F ≤ thin t x G :=
  sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h _ inter_subset_left) (ber_pos ht ht1 w).le

end Sparse
