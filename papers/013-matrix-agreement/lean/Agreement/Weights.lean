import Agreement.Core
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace Agreement
noncomputable section
open Finset
open scoped Classical

/-- A probability law including the possibility of atoms of mass zero. -/
structure Law (I : Type) [Fintype I] where
  wt : I → ℝ
  pos : ∀ i, 0 ≤ wt i
  total : ∑ i, wt i = 1

namespace Law
variable {I J : Type} [Fintype I] [Fintype J] (p : Law I) (q : Law J)

def prob (s : Finset I) := ∑ i ∈ s, p.wt i

def success (H : I → J → Prop) : ℝ :=
  ∑ i, p.wt i * q.prob (univ.filter (H i))

theorem nonneg (s : Finset I) : 0 ≤ p.prob s := sum_nonneg fun i _ => p.pos i

theorem mono {s t : Finset I} (h : s ⊆ t) : p.prob s ≤ p.prob t :=
  sum_le_sum_of_subset_of_nonneg h (fun i _ _ => p.pos i)

@[simp] theorem full : p.prob univ = 1 := p.total

theorem bound (s : Finset I) : p.prob s ≤ 1 := (p.mono (subset_univ _)).trans_eq p.full

theorem inhabited {s : Finset I} (h : 0 < p.prob s) : s.Nonempty := by
  by_contra! h'
  simp [not_nonempty_iff_eq_empty.mp h',prob] at h

theorem cap {u : ℝ} (h : ∀ i, p.wt i ≤ u) (s : Finset I) :
    p.prob s ≤ s.card * u := by
  simpa only [sum_const,nsmul_eq_mul] using
    (sum_le_sum (s := s) (f := p.wt) (g := fun _ => u) (fun i _ => h i))

theorem swap (H : I → J → Prop) (s : Finset J) :
    (∑ i, p.wt i * q.prob (s.filter (H i))) =
      ∑ j ∈ s, q.wt j * p.prob (univ.filter (fun i => H i j)) := by
  simp only [prob,sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [mul_comm]

/-- A cutoff leaves a large set even for nonuniform weights. -/
theorem cutoff (f : I → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hf : ∀ i, f i ≤ b) :
    (∑ i, p.wt i * f i) ≤ a + p.prob (univ.filter (fun i => a ≤ f i)) * b := by
  have e : (∑ i, p.wt i * a) = a := by rw [← sum_mul, total, one_mul]
  rw [prob,sum_filter,sum_mul,← e,← sum_add_distrib]
  simp only [e]
  apply sum_le_sum
  intro i _
  split_ifs with h
  · exact (mul_le_mul_of_nonneg_left (hf i) (p.pos i)).trans
      (le_add_of_nonneg_left (mul_nonneg (p.pos i) ha))
  · rw [zero_mul,add_zero]
    exact mul_le_mul_of_nonneg_left (le_of_not_ge h) (p.pos i)

theorem witness (f : I → ℝ) {a : ℝ} (h : a ≤ ∑ i, p.wt i * f i) :
    ∃ i, a ≤ f i := by
  have hn : (univ : Finset I).Nonempty := p.inhabited (by rw [full]; norm_num)
  obtain ⟨i,_,hi⟩ := exists_max_image univ f hn
  refine ⟨i,h.trans ?_⟩
  have := sum_le_sum (s := univ) (fun j hj => mul_le_mul_of_nonneg_left (hi j hj) (p.pos j))
  rwa [← sum_mul, total, one_mul] at this

/-- The same reference set works for all further restrictions. -/
theorem reference (H : I → J → Prop) {ρ : ℝ} (hp : 0 < ρ) (hs : ρ ≤ p.success q H) :
    ∃ (i₀ : I) (s : Finset J), (ρ/2)^2 ≤ q.prob s ∧
      ∀ j ∈ s, H i₀ j ∧ ρ/2 ≤ p.prob (univ.filter (fun i => H i j)) := by
  let f (j : J) := p.prob (univ.filter (fun i => H i j))
  let t := univ.filter (fun j => ρ/2 ≤ f j)
  have ht : ρ/2 ≤ q.prob t := by
    have hc := q.cutoff f (a := ρ/2) (b := 1) (by linarith) (fun j => p.bound _)
    change (∑ j, q.wt j * f j) ≤ ρ/2 + q.prob t * 1 at hc
    unfold success at hs
    rw [p.swap q H univ] at hs
    change ρ ≤ ∑ j, q.wt j * f j at hs
    linarith
  have hb : (ρ/2)^2 ≤ ∑ i, p.wt i * q.prob (t.filter (H i)) := by
    rw [p.swap q H t, sq]
    refine (mul_le_mul_of_nonneg_right ht (show 0 ≤ ρ/2 by linarith)).trans ?_
    unfold prob
    rw [sum_mul]
    exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (mem_filter.mp hj).2 (q.pos j)
  obtain ⟨i,hi⟩ := p.witness _ hb
  refine ⟨i,t.filter (H i),hi,fun j hj => ?_⟩
  exact ⟨(mem_filter.mp hj).2, (mem_filter.mp (mem_filter.mp hj).1).2⟩

/-- Many left inputs succeed on a prescribed fraction of a selected right set. -/
theorem good_mass (H : I → J → Prop) (s : Finset J) {ρ : ℝ} (hp : 0 < ρ)
    (hs : 0 < q.prob s) (h : ∀ j ∈ s, ρ/2 ≤ p.prob (univ.filter (fun i => H i j))) :
    ρ/4 ≤ p.prob (univ.filter (fun i => q.prob s * (ρ/4) ≤ q.prob (s.filter (H i)))) := by
  let f (i : I) := q.prob (s.filter (H i))
  have bl : q.prob s * (ρ/2) ≤ ∑ i, p.wt i * f i := by
    unfold f
    rw [swap]
    unfold prob
    rw [sum_mul]
    exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (h j hj) (q.pos j)
  have ub := p.cutoff f (a := q.prob s * (ρ/4)) (b := q.prob s)
    (by positivity) (fun i => q.mono (filter_subset _ _))
  apply le_of_mul_le_mul_right _ hs
  linarith only [bl,ub]

end Law
end
end Agreement
