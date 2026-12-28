import SparseSample
/-! Reduction of the bad-prefix probability to two small conditional
means, one at the half-mask and one at the sparse observation rate. -/
noncomputable section
namespace Sparse
open Finset
variable {V Ω : Type*} [Fintype V] [DecidableEq V] {p t q r : ℝ} {μ : Law (Finset V)}

def flag (P : Law Ω) (S : Ω → Finset V) (q : ℝ) (B : Finset V)
    (v : V) (s : Finset V) : ℝ := if bad P S q B v (s ∩ B) then 1 else 0

theorem flag_bound (P : Law Ω) (S : Ω → Finset V) (q : ℝ) (B : Finset V) (v : V) :
    P.E (fun i => if v ∈ S i then flag P S q B v (S i) else 0) ≤
      q * P.E (fun i => flag P S q B v (S i)) := by
  let G (t : Finset V) : ℝ := if bad P S q B v t then 1 else 0
  change P.E (fun i => if v ∈ S i then G (S i ∩ B) else 0) ≤ q * P.E (fun i => G (S i ∩ B))
  rw [P.fiber (fun i => S i ∩ B) (fun t i => if v ∈ S i then G t else 0),
      P.fiber (fun i => S i ∩ B) (fun t _ => G t),mul_sum]
  apply sum_le_sum
  intro t _
  by_cases h : bad P S q B v t
  · have he (i) : (if S i ∩ B = t then if v ∈ S i then G t else 0 else 0) =
        if S i ∩ B = t ∧ v ∈ S i then (1:ℝ) else 0 := by
      by_cases hi : S i ∩ B = t <;> simp [hi,G,h]
    simp_rw [he]
    rw [show G t = 1 by simp [G,h]]
    exact le_of_lt h
  · simp [G,h,P.const]

namespace Tilt
variable (A : Tilt p μ)

def avg (t : ℝ) (F : Finset V → ℝ) :=
  ∑ x, col A.mat x * thin t x F

def weight (t : ℝ) (u) := Frag.ber (p*t) u * A.g t u

theorem avg_eq (ht : 0 < t) (ht1 : t < 1) (F : Finset V → ℝ) :
    A.avg t F = ∑ u, A.weight t u * F u := by
  simp only [avg,A.obs ht ht1,weight,mul_assoc]

theorem weight_nn (ht : 0 < t) (ht1 : t < 1) (u) : 0 ≤ A.weight t u :=
  mul_nonneg (ber_pos (rate_prod A.hp A.hp1 ht ht1).1
    (rate_prod A.hp A.hp1 ht ht1).2 u).le (A.g_nn ht ht1 u)

theorem weight_sum (ht : 0 < t) (ht1 : t < 1) : ∑ u, A.weight t u = 1 := by
  simpa only [avg,thin_const,mul_one,A.plan.col_sum] using
    (A.avg_eq ht ht1 (fun _ => 1)).symm

theorem avg_sum (ht : 0 < t) (ht1 : t < 1) (F : V → Finset V → ℝ) :
    A.avg t (fun u => ∑ v, F v u) = ∑ v, A.avg t (F v) := by
  simp only [A.avg_eq ht ht1,mul_sum]
  exact sum_comm

theorem avg_comp (ht : 0 < t) (ht1 : t < 1) (hr : 0 < r) (hr1 : r < 1)
    (F : Finset V → ℝ) : A.avg t (fun u => thin r u F) = A.avg (t*r) F := by
  simp only [avg,thin_comp ht ht1 hr hr1]

theorem flag_force (ht : 0 < t) (ht1 : t < 1) (q : ℝ) (B : Finset V) (v : V) (hv : v ∉ B) :
    let D := flag (A.sample ht ht1) mask q B v
    (p*t) * (∑ x, col A.mat x * ratio A.f {v} x * thin t x D) ≤ q * A.avg t D := by
  intro D
  have hh := flag_bound (A.sample ht ht1) mask q B v
  have hd (s : Finset V) : D (s ∪ {v}) = D s := by
    have he : (s ∪ {v}) ∩ B = s ∩ B := by ext i; by_cases h : i = v <;> simp [h,hv]
    simp only [D,flag,he]
  rw [← A.force ht ht1 v D hd,← A.sample_mask ht ht1,avg,← A.sample_mask ht ht1]
  exact hh

theorem flag_transfer (ht : 0 < t) (ht1 : t < 1) (hr : 0 < r) (hr1 : r < 1)
    {l a : ℝ} (hl : 0 < l) (hl1 : l < 1) (he : t*r = l)
    (B : Finset V) (v : V) (hv : v ∉ B) :
    let D := flag (A.sample hl hl1) mask (a * (p*l)) B v
    A.avg t (fun u => A.b t {v} u * thin r u D) ≤ a * A.avg l D := by
  intro D
  have hh := A.flag_force hl hl1 (a*(p*l)) B v hv
  unfold avg
  rw [← A.transfer ht ht1]
  simp only [thin_comp ht ht1 hr hr1,he]
  apply le_of_mul_le_mul_left _ (mul_pos A.hp hl)
  rw [← mul_assoc,mul_comm (p*l) a]
  exact hh

end Tilt
end Sparse
