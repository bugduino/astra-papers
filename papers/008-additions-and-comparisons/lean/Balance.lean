import Uniform
namespace Astra
noncomputable section
open Classical Finset
variable {J L : Type} [Fintype J] [Fintype L] [DecidableEq J] [Nonempty L]

def err (l a : L) : ℤ := (if a = l then (Fintype.card L : ℤ) else 0) - 1
def tilt (x : J → L) (l : L) := ∑ j, err l (x j)

lemma err_sum (l : L) : ∑ a, err l a = 0 := by
  simp [err,sum_sub_distrib]

lemma err_sq (l : L) : ∑ a, err l a ^ 2 = (Fintype.card L : ℤ) * (Fintype.card L - 1) := by
  have he (a : L) : err l a ^ 2 =
      (if a = l then (Fintype.card L : ℤ) * (Fintype.card L - 2) else 0) + 1 := by
    by_cases h : a = l <;> simp [err,h] <;> ring
  simp [he,sum_add_distrib]
  ring

lemma err_pair (l : L) (i j : J) :
    ∑ x : J → L, err l (x i) * err l (x j) =
      if i = j then (Fintype.card (J → L) : ℤ) * (Fintype.card L - 1) else 0 := by
  have hp : (Fintype.card L : ℤ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply mul_left_cancel₀ hp
  by_cases h : i = j
  · subst j
    rw [if_pos rfl]
    have he := average_at i (fun (_ : J → L) a => err l a ^ 2) (fun _ _ => rfl)
    simp only [nsmul_eq_mul,err_sq,sum_const,card_univ] at he
    simp_rw [← pow_two]
    rw [he]
    ring
  · have he := average_at i (fun (x : J → L) a => err l a * err l (x j))
      (fun x a => by simp [exchange,Ne.symm h])
    simp only [nsmul_eq_mul,← sum_mul,err_sum,zero_mul,sum_const_zero] at he
    rw [if_neg h,mul_zero]
    exact he

lemma tilt_sq (J : Type) [Fintype J] [DecidableEq J] (l : L) :
    ∑ x : J → L, tilt x l ^ 2 =
      (Fintype.card J : ℤ) * (Fintype.card (J → L) * (Fintype.card L - 1)) := by
  simp only [tilt,pow_two,sum_mul_sum]
  rw [sum_comm]
  have h (i : J) : ∑ x : J → L, ∑ j, err l (x i) * err l (x j) =
      (Fintype.card (J → L) : ℤ) * (Fintype.card L - 1) := by
    rw [sum_comm]
    simp [err_pair]
  simp [h]

def Balanced (x : J → L) (c : ℕ) := ∀ l, (univ.filter fun i => x i = l).card ≤ c

lemma imbalance {x : J → L} {c : ℕ} (hm : 2 * Fintype.card J ≤ Fintype.card L * c)
    (hx : ¬ Balanced x c) :
    ((Fintype.card L : ℤ) * c)^2 ≤ 4 * ∑ l, tilt x l ^ 2 := by
  unfold Balanced at hx
  push_neg at hx
  obtain ⟨l,hl⟩ := hx
  have ht : tilt x l = ((univ.filter fun i => x i = l).card : ℤ) * Fintype.card L - Fintype.card J := by
    simp [tilt,err,sum_sub_distrib,← sum_filter]
  have h1 : (Fintype.card L : ℤ) * c ≤ 2 * tilt x l := by
    have hh : (c:ℤ)* Fintype.card L ≤
        ((univ.filter fun i => x i = l).card : ℤ) * Fintype.card L := by
      exact_mod_cast Nat.mul_le_mul_right _ hl.le
    have h2 : (2:ℤ)* Fintype.card J ≤ Fintype.card L * (c:ℤ) := by exact_mod_cast hm
    rw [ht]
    linarith
  have h2 := single_le_sum (f:=fun a => tilt x a ^ 2) (fun a _ => sq_nonneg _) (mem_univ l)
  calc
    _ ≤ (2 * tilt x l)^2 := pow_le_pow_left₀ (by positivity) h1 2
    _ = 4 * (tilt x l)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by decide)

theorem unbalanced_count (J L : Type) [Fintype J] [DecidableEq J] [Fintype L] [Nonempty L]
    {c : ℕ} (hp : 0 < c) (hm : 2 * Fintype.card J ≤ Fintype.card L * c)
    (hs : 16 * Fintype.card J ≤ c^2) :
    4 * (univ.filter fun x : J → L => ¬ Balanced x c).card ≤ Fintype.card (J → L) := by
  let B := univ.filter fun x : J → L => ¬ Balanced x c
  let r : ℤ := Fintype.card L
  let n : ℤ := Fintype.card (J → L)
  let m : ℤ := Fintype.card J
  have he : (B.card : ℤ) * (r*c)^2 ≤ 4 * (r * (m * (n * (r-1)))) := by
    calc
      _ = ∑ _x ∈ B, (r*c)^2 := by simp
      _ ≤ ∑ x ∈ B, 4 * ∑ l, tilt x l ^ 2 :=
        sum_le_sum (fun x hx => imbalance hm (mem_filter.mp hx).2)
      _ ≤ ∑ x : J → L, 4 * ∑ l, tilt x l ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => mul_nonneg (by decide) (sum_nonneg fun _ _ => sq_nonneg _))
      _ = _ := by
        rw [← mul_sum,sum_comm]
        simp [tilt_sq,r,n,m]
  have hr : 0 < r := by unfold r; exact_mod_cast Fintype.card_pos
  have hn : 0 ≤ n := by unfold n; positivity
  have hm' : 0 ≤ m := by unfold m; positivity
  have hc : 16*m ≤ (c:ℤ)^2 := by unfold m; exact_mod_cast hs
  have hb : 4 * (B.card : ℤ) ≤ n := by
    apply le_of_mul_le_mul_right _ (show (0:ℤ) < (r*c)^2 by positivity)
    calc
      _ = 4 * ((B.card : ℤ) * (r*c)^2) := by ring
      _ ≤ 4 * (4 * (r * (m * (n * (r-1))))) := by linarith
      _ ≤ n * (r^2 * (16*m)) := by nlinarith [show 0 ≤ m*n*r by positivity]
      _ ≤ n * (r*c)^2 := by rw [mul_pow]; gcongr
  unfold n B at hb
  exact_mod_cast hb

#print axioms unbalanced_count
end
end Astra
