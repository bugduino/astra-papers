import SparseLower

/-! Variational choice of sparse subset. Minimize a weighted quadratic
first. Its exchange condition also solves the KL problem and handles
zero-mass columns without any directional derivative at zero. -/
noncomputable section
namespace Sparse
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
abbrev Matrix (V : Type*) := Finset V → Finset V → ℝ

structure Plan (μ : Law (Finset V)) (π : Matrix V) : Prop where
  nn : ∀ y x, 0 ≤ π y x
  row : ∀ y, ∑ x, π y x = μ.mass y
  sub : ∀ y x, ¬ x ⊆ y → π y x = 0

def col (π : Matrix V) (x : Finset V) := ∑ y, π y x

def density (b : Finset V → ℝ) (π : Matrix V) (x : Finset V) := col π x / b x

def energy (b : Finset V → ℝ) (π : Matrix V) := ∑ x, (col π x)^2 / b x

def Optimal (b : Finset V → ℝ) (π : Matrix V) : Prop :=
  ∀ y x z, 0 < π y x → z ⊆ y → density b π x ≤ density b π z

variable {μ : Law (Finset V)} {π : Matrix V} {b : Finset V → ℝ}

omit [DecidableEq V] in
theorem Plan.col_nn (h : Plan μ π) (x) : 0 ≤ col π x :=
  sum_nonneg fun y _ => h.nn y x

omit [DecidableEq V] in
theorem Plan.le_col (h : Plan μ π) (y x) : π y x ≤ col π x :=
  single_le_sum (fun y _ => h.nn y x) (mem_univ y)

omit [DecidableEq V] in
theorem Plan.col_sum (h : Plan μ π) : ∑ x, col π x = 1 := by
  unfold col
  rw [sum_comm]
  simp only [h.row,μ.mass_sum]

def emptyPlan (μ : Law (Finset V)) : Matrix V :=
  fun y x => if x = ∅ then μ.mass y else 0

theorem empty_plan (μ : Law (Finset V)) : Plan μ (emptyPlan μ) := by
  refine ⟨fun y x => ?_,fun y => ?_,fun y x h => ?_⟩
  · unfold emptyPlan
    split <;> simp [μ.mass_nn]
  · simp [emptyPlan]
  · have hn : x ≠ ∅ := by rintro rfl; simp at h
    simp [emptyPlan,hn]

omit [DecidableEq V] in
theorem plan_compact (μ : Law (Finset V)) : IsCompact {π | Plan μ π} := by
  have hc (y x : Finset V) : Continuous (fun π : Matrix V => π y x) :=
    (continuous_apply x).comp (continuous_apply y)
  have hc₁ : IsClosed {π : Matrix V | ∀ y x, 0 ≤ π y x} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun y => isClosed_iInter fun x => isClosed_le continuous_const (hc y x)
  have hc₂ : IsClosed {π : Matrix V | ∀ y, ∑ x, π y x = μ.mass y} := by
    rw [Set.setOf_forall]
    exact isClosed_iInter fun y => isClosed_eq (continuous_finset_sum _ (fun x _ => hc y x)) continuous_const
  have hc₃ : IsClosed {π : Matrix V | ∀ y x, ¬ x ⊆ y → π y x = 0} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun y => isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_eq (hc y x) continuous_const
  have hclosed : IsClosed {π | Plan μ π} := by
    have hh : {π | Plan μ π} = {π : Matrix V | ∀ y x, 0 ≤ π y x} ∩
        {π : Matrix V | ∀ y, ∑ x, π y x = μ.mass y} ∩
        {π : Matrix V | ∀ y x, ¬ x ⊆ y → π y x = 0} :=
      Set.ext fun _ => ⟨fun h => ⟨⟨h.nn,h.row⟩,h.sub⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩
    rw [hh]
    exact (hc₁.inter hc₂).inter hc₃
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : Matrix V)) (b := 1)) hclosed
  intro π h
  change Plan μ π at h
  refine ⟨h.nn,fun y x => ?_⟩
  change π y x ≤ 1
  rw [← h.col_sum]
  exact (h.le_col y x).trans (single_le_sum (fun x _ => h.col_nn x) (mem_univ x))

def move (π : Matrix V) (y x z : Finset V) (d : ℝ) : Matrix V := fun t s =>
  π t s + (if t = y then if s = z then d else 0 else 0) -
    (if t = y then if s = x then d else 0 else 0)

theorem move_plan (h : Plan μ π) (y x z : Finset V) (hz : z ⊆ y) {d : ℝ}
    (hd : 0 < d) (hd' : d ≤ π y x) : Plan μ (move π y x z d) := by
  refine ⟨fun t s => ?_, fun t => ?_,fun t s hs => ?_⟩
  · by_cases ht : t = y
    · subst t
      by_cases hs : s = x
      · subst s; simp only [move,if_true]; split <;> linarith
      · simp only [move,if_true,if_neg hs]; split <;> linarith [h.nn y s]
    · simpa [move,ht] using h.nn t s
  · by_cases ht : t = y
    · simp [move,ht,sum_sub_distrib,sum_add_distrib,h.row]
    · simpa [move,ht] using h.row t
  · by_cases ht : t = y
    · subst t
      have hs' : s ≠ z := by rintro rfl; contradiction
      have hs'' : s ≠ x := by rintro rfl; linarith [h.sub y s hs]
      simp [move,h.sub y s hs,hs',hs'']
    · simp [move,ht,h.sub t s hs]

theorem move_col (π : Matrix V) (y x z : Finset V) (d : ℝ) (s : Finset V) :
    col (move π y x z d) s =
    col π s + (if s = z then d else 0) - (if s = x then d else 0) := by
  simp [col,move,sum_sub_distrib,sum_add_distrib]

theorem move_energy (b : Finset V → ℝ) (π : Matrix V) (y x z : Finset V)
    (hxz : x ≠ z) (d : ℝ) :
    energy b (move π y x z d) = energy b π +
      d*(2*(density b π z - density b π x) + d*((b z)⁻¹ + (b x)⁻¹)) := by
  let A := d*(2*density b π z + d*(b z)⁻¹)
  let B := d*(-2*density b π x + d*(b x)⁻¹)
  have he (s : Finset V) : col (move π y x z d) s ^ 2 / b s = col π s ^ 2 / b s +
        (if s = z then A else 0) + (if s = x then B else 0) := by
    rw [move_col]
    by_cases hz : s = z
    · subst s
      simp only [if_true,if_neg hxz.symm,A,density,div_eq_mul_inv]
      ring
    by_cases hx : s = x
    · subst s
      simp only [if_true,if_neg hxz,B,density,div_eq_mul_inv]
      ring
    simp [hz,hx]
  unfold energy
  simp only [he,sum_add_distrib,Fintype.sum_ite_eq']
  unfold A B
  ring

theorem optimal_exists (μ : Law (Finset V)) (hb : ∀ x, 0 < b x) :
    ∃ π, Plan μ π ∧ Optimal b π := by
  have hc : Continuous (energy b) := by
    unfold energy col
    apply continuous_finset_sum
    intro x _
    exact ((continuous_finset_sum _ (fun y _ =>
      (continuous_apply x).comp (continuous_apply y))).pow 2).div_const _
  obtain ⟨π,hπ,hmin⟩ := (plan_compact μ).exists_isMinOn
    ⟨emptyPlan μ,empty_plan μ⟩ hc.continuousOn
  refine ⟨π,hπ,fun y x z hxy hz => ?_⟩
  by_contra! hlt
  have hxz : x ≠ z := by rintro rfl; exact lt_irrefl _ hlt
  let G := density b π x - density b π z
  let L := (b z)⁻¹ + (b x)⁻¹
  have hp : 0 < G := sub_pos.mpr hlt
  have hL : 0 < L := add_pos (inv_pos.mpr (hb _)) (inv_pos.mpr (hb _))
  let d := min (π y x) (G/L)
  have hd : 0 < d := lt_min hxy (div_pos hp hL)
  have hd' : d*L ≤ G := (le_div_iff₀ hL).mp (min_le_right _ _)
  have hm := hmin (show move π y x z d ∈ {π | Plan μ π} from
    move_plan hπ y x z hz hd (min_le_left _ _))
  change energy b π ≤ energy b (move π y x z d) at hm
  rw [move_energy _ _ _ _ _ hxz] at hm
  have hn : 2*(density b π z - density b π x) + d*L < 0 := by
    unfold G at hd'; linarith
  exact (not_lt_of_ge hm) (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hd hn))

end Sparse
