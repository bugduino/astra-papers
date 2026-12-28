import SparseRepBase

/-! Joint repetitions conditional on the common set. Each observation
is a thinning of K, while their reference mixture is exactly independent. -/
noncomputable section
namespace Sparse
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {p t d : ℝ} {r : ℕ}

theorem prior_below (hp : 0 < p) (h1 : p < 1) (ht : 0 < t) (ht1 : t < 1)
    (s : Finset V) (F : Finset V → ℝ) :
    (∑ K ∈ s.powerset, Frag.ber p K * thin t K F) =
      (∑ z, Frag.ber (p*t) z * (if z ⊆ s then F z else 0)) *
        (1-remain p t)^(univ \ s).card := by
  let G (K z : Finset V) := if K ⊆ s then F z else 0
  have he (K : Finset V) : thin t K (G K) = if K ⊆ s then thin t K F else 0 := by
    by_cases h : K ⊆ s <;> simp only [G,h,if_true,if_false,thin_const]
  have hr := remain_bounds hp h1 ht ht1
  have hu (z : Finset V) :
      (∑ w, Frag.ber (remain p t) w * G (w ∪ z) z) =
        (if z ⊆ s then F z else 0) * (1-remain p t)^(univ \ s).card := by
    rw [← prob_subset hr.1 hr.2,mul_sum]
    exact sum_congr rfl fun w _ => by
      by_cases hw : w ⊆ s <;> by_cases hz : z ⊆ s <;> simp [G,union_subset_iff,hw,hz,mul_comm]
  have hh := posterior hp h1 ht ht1 G
  have hs : s.powerset = univ.filter (· ⊆ s) := by ext; simp
  simp only [he,hu,← mul_assoc,← sum_mul,mul_ite,mul_zero] at hh
  rw [hs,sum_filter]
  simpa only [mul_ite,mul_zero] using hh

def transition (p t d : ℝ) (K : Finset V) (x : ArrayOn V r) :=
  iid (Frag.ber (p*t)) x * (∑ w, if joined x w = K then Frag.ber d w else 0)

theorem transition_sum (p t d : ℝ) (x : ArrayOn V r) :
    (∑ K, transition p t d K x) = iid (Frag.ber (p*t)) x := by
  unfold transition
  rw [← mul_sum,sum_comm]
  simp [Frag.ber_sum]

theorem transition_single (hp : 0 < p) (h1 : p < 1) (ht : 0 < t) (ht1 : t < 1)
    (hd : 0 < d) (hd1 : d < 1) (he : (1-d)*(1-p*t)^(r-1) = 1-remain p t)
    (K : Finset V) (i : Fin r) (F : Finset V → ℝ) :
    (∑ x : ArrayOn V r, transition p t d K x * F (x i)) =
      Frag.ber p K * thin t K F := by
  let X (s : Finset V) := ∑ x : ArrayOn V r, transition p t d s x * F (x i)
  let Y (s : Finset V) := Frag.ber p s * thin t s F
  refine below_unique X Y ?_ K
  intro s
  have hpt := rate_prod hp h1 ht ht1
  unfold X Y
  rw [prior_below hp h1 ht ht1,← he,← joined_le hpt.1 hpt.2 hd hd1 i s F,sum_comm]
  refine sum_congr rfl fun x _ => ?_
  unfold transition
  simp only [mul_assoc,← mul_sum,← sum_mul]
  congr 1
  rw [sum_comm,sum_mul]
  refine sum_congr rfl fun w _ => ?_
  simp [mem_powerset,mul_ite,ite_mul]

structure Repetitions (V : Type*) [Fintype V] [DecidableEq V] (r : ℕ) (p t : ℝ) where
  kernel : Finset V → Law (ArrayOn V r)
  single : ∀ K i F, (kernel K).E (fun x => F (x i)) = thin t K F
  mix : ∀ F, (∑ K, Frag.ber p K * (kernel K).E F) =
    ∑ x, iid (Frag.ber (p*t)) x * F x

theorem repetitions_exist (V : Type*) [Fintype V] [DecidableEq V] (hp : 0 < p)
    (h1 : p < 1) (ht : 0 < t) (ht1 : t < 1) (hr : 0 < r) (h : (r:ℝ)*t < 1) :
    Nonempty (Repetitions V r p t) := by
  obtain ⟨d,hd,hd1,he⟩ := extra_exists hp h1 ht ht1 hr h
  let m := fun (K : Finset V) (x : ArrayOn V r) => transition p t d K x / Frag.ber p K
  have hpt := rate_prod hp h1 ht ht1
  have hn (K : Finset V) (x : ArrayOn V r) : 0 ≤ m K x :=
    div_nonneg (mul_nonneg (prod_nonneg fun _ _ => (ber_pos hpt.1 hpt.2 _).le)
      (sum_nonneg fun _ _ => by split; exact (ber_pos hd hd1 _).le; exact le_rfl))
      (ber_pos hp h1 _).le
  have hs (K) (i : Fin r) (F : Finset V → ℝ) :
      (∑ x : ArrayOn V r, m K x * F (x i)) = thin t K F := by
    simp only [m,div_mul_eq_mul_div]
    simp only [div_eq_mul_inv,← sum_mul]
    rw [transition_single hp h1 ht ht1 hd hd1 he K i F]
    field_simp [(ber_pos hp h1 K).ne']
  have hm (K) : ∑ x, m K x = 1 := by
    simpa only [thin_const,mul_one] using hs K ⟨0,hr⟩ (fun _ => 1)
  refine ⟨⟨fun K => Law.ofMass (m K) (hn K) (hm K),hs,?_⟩⟩
  intro F
  change (∑ K, Frag.ber p K * ∑ x, m K x * F x) = _
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have h' (K) : Frag.ber p K * m K x = transition p t d K x :=
    mul_div_cancel₀ _ (ber_pos hp h1 K).ne'
  simp only [← mul_assoc,h',← sum_mul,transition_sum]

end Sparse
