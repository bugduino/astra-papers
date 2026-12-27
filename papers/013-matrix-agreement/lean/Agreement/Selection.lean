import Agreement.Projection
import Agreement.Density

namespace Agreement
noncomputable section
open Finset Module
open scoped Classical
variable {F I J V Y : Type} [Field F] [Fintype F] [Fintype I] [Fintype J]
  [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [AddCommGroup Y] [Module F Y] {ρ c : ℝ}

def loss (F : Type) [Fintype F] (p : Law I) (S : Finset I) : ℝ :=
  -Real.logb (Q F) (p.prob S)

theorem loss_le (F : Type) [Field F] [Fintype F] (p : Law I) {S : Finset I}
    {a : ℝ} (h : Q F ^ (-a) ≤ p.prob S) : loss F p S ≤ a := by
  have hq := field_gt F
  have hp : 0 < Q F := by linarith
  have hu := Real.logb_le_logb_of_le hq (by positivity) h
  rw [Real.logb_rpow hp hq.ne'] at hu
  unfold loss
  linarith

theorem loss_diff (F : Type) [Field F] [Fintype F] (p : Law I) {S T : Finset I}
    (hp : 0 < ρ) (ht : 0 < p.prob T) (h : p.prob T * (ρ/4) ≤ p.prob S) :
    loss F p S - loss F p T ≤ cost F ρ := by
  have hq := field_gt F
  have hp' : 0 < Q F := by linarith
  have hl := Real.logb_le_logb_of_le hq (by positivity)
    ((mul_le_mul_of_nonneg_left (cost_bound F hp) ht.le).trans h)
  rw [Real.logb_mul ht.ne' (by positivity),Real.logb_rpow hp' hq.ne'] at hl
  unfold loss
  linarith

/-- Atom bounds force every set of low loss to have a large affine span. -/
theorem affine_lower [Fintype V] (p : Law V) {S : Finset V} (U : Submodule F V)
    {m : ℝ} (cap : ∀ i, p.wt i ≤ Q F ^ (-m)) (hs : 0 < p.prob S)
    (diff : ∀ x ∈ S, ∀ y ∈ S, x-y ∈ U) :
    m - loss F p S ≤ (finrank F U:ℝ) := by
  have e := affine_count U S diff
  have h := mass_bound F cap S 0 (finrank F U) (by simpa using e)
  have he := (Real.logb_le_iff_le_rpow (field_gt F) hs).mpr h
  unfold loss
  push_cast at he
  linarith

theorem Law.trim (q : Law I) (S : Finset I) :
    q.prob (S.filter fun i => 0 < q.wt i) = q.prob S := by
  unfold Law.prob
  rw [sum_filter]
  refine sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rfl
  · exact le_antisymm (q.pos i) (le_of_not_gt h)

theorem Law.strict (q : Law I) (T : Finset I) (hne : T.Nonempty)
    (h : ∀ i ∈ T, 0 < q.wt i) : 0 < q.prob T :=
  sum_pos h hne

/-- The selected space is common to every residual map. The hypotheses here
are only the success of the original relation and a positive penalty. -/
theorem weighted_selection (F Y : Type) [Field F] [Fintype F] [Module F V]
    [FiniteDimensional F V] [AddCommGroup Y] [Module F Y]
    (p : Law I) (q : Law J) (H : I → J → Prop) (v : J → V)
    (hp : 0 < ρ) (hw : ρ ≤ p.success q H) (hc : 0 < c) :
    ∃ (i₀ : I) (T : Finset J) (G : Finset I),
      0 < q.prob T ∧ ρ/4 ≤ p.prob G ∧
      c * (loss F q T - 2*cost F ρ) ≤ (finrank F V : ℝ) ∧
      ∀ i ∈ G, ∀ (L : V →ₗ[F] Y) (b : Y),
        (∀ j, H i₀ j → H i j → L (v j) = b) →
        (finrank F (LinearMap.range (L.domRestrict (differences F v T))) : ℝ)
          ≤ c * cost F ρ := by
  obtain ⟨i₀,S₁,mS₁,ref⟩ := p.reference q H hp hw
  let S := S₁.filter (fun j => 0 < q.wt j)
  have hm : (ρ/2)^2 ≤ q.prob S := by rw [show q.prob S = q.prob S₁ from q.trim S₁]; exact mS₁
  have hq := field_gt F
  have pq : 0 < Q F := by linarith
  have hl : loss F q S ≤ 2*cost F ρ := by
    apply loss_le
    have e : -(2*cost F ρ) = -cost F ρ * (2:ℕ) := by norm_num; ring
    rw [e,Real.rpow_mul_natCast pq.le]
    exact (pow_le_pow_left₀ (by positivity) (show Q F ^ (-cost F ρ) ≤ ρ/2 by
      linarith [cost_bound F hp]) 2).trans hm
  obtain ⟨T,ts,tn,lt,cond⟩ := select (F:=F) (Y:=Y) v S
    (q.inhabited (lt_of_lt_of_le (by positivity) hm)) (loss F q) c
  have ht := q.strict T tn (fun j hj => (mem_filter.mp (ts hj)).2)
  have good (j : J) (hj : j ∈ T) := ref j (mem_filter.mp (ts hj)).1
  have hg := p.good_mass q H T hp ht fun j hj => (good j hj).2
  refine ⟨i₀,T,_,ht,hg,?_,?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hl _) hc.le) lt
  · intro i hi L b e
    have hu : q.prob T * (ρ/4) ≤ q.prob (T.filter (H i)) := (mem_filter.mp hi).2
    have hn := q.inhabited (lt_of_lt_of_le (by positivity) hu)
    refine (cond _ (filter_subset _ _) hn L b ?_).trans
      (mul_le_mul_of_nonneg_left (loss_diff F q hp ht hu) hc.le)
    exact fun j hj => e j (good j (mem_filter.mp hj).1).1 (mem_filter.mp hj).2
end
end Agreement
