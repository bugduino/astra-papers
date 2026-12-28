import SparseSupply

/-! The two finite transport optimization problems of Theorem 4.1.
Both infima are attained when 0 < q < 1. -/
noncomputable section
namespace Sparse
open Finset
open Real (log)
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]
  {μ : Law (Finset V)} {q E : ℝ} {M : Matrix V}

structure Joint (μ : Law (Finset V)) (M : Matrix V) : Prop where
  nn : ∀ y x, 0 ≤ M y x
  row : ∀ y, ∑ x, M y x = μ.mass y

def Exact (μ : Law (Finset V)) (q : ℝ) (M : Matrix V) :=
  Joint μ M ∧ ∀ x, col M x = Frag.ber q x

def fail (M : Matrix V) := ∑ y, ∑ x, M y x * lost y x

def bits (q : ℝ) (M : Matrix V) := kl (col M) (Frag.ber q) / log 2

def minError (μ : Law (Finset V)) (q : ℝ) := sInf (fail '' {M | Exact μ q M})

def minEntropy (μ : Law (Finset V)) (q : ℝ) := sInf (bits q '' {M | Plan μ M})

omit [DecidableEq V] in
theorem Joint.sum (h : Joint μ M) : ∑ y, ∑ x, M y x = 1 := by
  simp only [h.row,μ.mass_sum]

theorem Joint.fail_le (h : Joint μ M) : fail M ≤ 1 := by
  rw [← h.sum]
  refine sum_le_sum fun y _ => sum_le_sum fun x _ => ?_
  unfold lost
  split <;> simp [h.nn]

omit [DecidableEq V] in
theorem Joint.entry (h : Joint μ M) (y x) : M y x ≤ 1 := by
  rw [←h.sum]
  exact (single_le_sum (fun x _ => h.nn y x) (mem_univ x)).trans
    (single_le_sum (fun y _ => sum_nonneg (fun x _ => h.nn y x)) (mem_univ y))

omit [DecidableEq V] in
theorem exact_compact (μ : Law (Finset V)) (q : ℝ) : IsCompact {M | Exact μ q M} := by
  have hc (y x : Finset V) : Continuous (fun M : Matrix V => M y x) :=
    (continuous_apply x).comp (continuous_apply y)
  have hc₁ : IsClosed {M : Matrix V | ∀ y x, 0 ≤ M y x} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun y => isClosed_iInter fun x => isClosed_le continuous_const (hc y x)
  have hc₂ : IsClosed {M : Matrix V | ∀ y, ∑ x, M y x = μ.mass y} := by
    rw [Set.setOf_forall]
    exact isClosed_iInter fun y => isClosed_eq
      (continuous_finset_sum _ (fun x _ => hc y x)) continuous_const
  have hc₃ : IsClosed {M : Matrix V | ∀ x, col M x = Frag.ber q x} := by
    rw [Set.setOf_forall]
    exact isClosed_iInter fun x => isClosed_eq
      (continuous_finset_sum _ (fun y _ => hc y x)) continuous_const
  have he : {M | Exact μ q M} = {M : Matrix V | ∀ y x, 0 ≤ M y x} ∩
      {M : Matrix V | ∀ y, ∑ x, M y x = μ.mass y} ∩
      {M : Matrix V | ∀ x, col M x = Frag.ber q x} :=
    Set.ext fun _ => ⟨fun h => ⟨⟨h.1.nn,h.1.row⟩,h.2⟩,fun h => ⟨⟨h.1.1,h.1.2⟩,h.2⟩⟩
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : Matrix V)) (b := 1))
    (he.symm ▸ ((hc₁.inter hc₂).inter hc₃))
  intro M h
  change Exact μ q M at h
  exact ⟨h.1.nn,h.1.entry⟩

theorem error_min (μ : Law (Finset V)) (hq : 0 < q) (h1 : q < 1) :
    IsLeast (fail '' {M | Exact μ q M}) (minError μ q) := by
  have hc : Continuous (fail (V:=V)) := by
    exact continuous_finset_sum _ fun y _ => continuous_finset_sum _ fun x _ =>
      ((continuous_apply x).comp (continuous_apply y)).mul continuous_const
  have hi : Exact μ q (fun y x => μ.mass y * Frag.ber q x) := by
    refine ⟨⟨fun y x => mul_nonneg (μ.mass_nn y) (Frag.ber_nn hq.le h1.le x),?_⟩,?_⟩
    · intro y; simp [←mul_sum,Frag.ber_sum]
    · intro x; simp [col,←sum_mul,μ.mass_sum]
  obtain ⟨M,hM,hmin⟩ := (exact_compact μ q).exists_isMinOn ⟨_,hi⟩ hc.continuousOn
  have hl : IsLeast (fail '' {M | Exact μ q M}) (fail M) := by
    refine ⟨⟨M,hM,rfl⟩,?_⟩
    rintro _ ⟨M',hM',rfl⟩
    exact hmin hM'
  rwa [minError,hl.csInf_eq]

omit [DecidableEq V] in
theorem entropy_min (μ : Law (Finset V)) (hq : 0 < q) (h1 : q < 1) :
    IsLeast (bits q '' {M | Plan μ M}) (minEntropy μ q) := by
  obtain ⟨A⟩ := tilt_exists μ hq h1
  have hl : IsLeast (bits q '' {M | Plan μ M}) (bits q A.mat) := by
    refine ⟨⟨A.mat,A.plan,rfl⟩,?_⟩
    rintro _ ⟨M,hM,rfl⟩
    exact div_le_div_of_nonneg_right (A.cost_min hM) (Real.log_nonneg (by norm_num))
  rwa [minEntropy,hl.csInf_eq]

theorem min_upper (hq : 0 < q) (h1 : q < 1) (h : Upper μ q E) :
    minEntropy μ q ≤ E ∧ minError μ q ≤ min 1 E := by
  obtain ⟨⟨c⟩,M,hM,he⟩ := h
  have hj : Joint μ c.m := ⟨c.nn,c.row⟩
  have hx : Exact μ q c.m := ⟨hj,c.product⟩
  refine ⟨((entropy_min μ hq h1).2 (show bits q M ∈ _ from ⟨M,hM,rfl⟩)).trans he,?_⟩
  exact ((error_min μ hq h1).2 (show fail c.m ∈ _ from ⟨c.m,hx,rfl⟩)).trans
    (le_min hj.fail_le c.error)

def Joint.law (h : Joint μ M) : Law (Finset V × Finset V) :=
  Law.ofMass (fun i => M i.1 i.2) (fun _ => h.nn _ _)
    (by rw [Fintype.sum_prod_type]; exact h.sum)

omit [DecidableEq V] in
theorem Joint.first (h : Joint μ M) (A : Finset V → Prop) :
    h.law.prob (A ∘ Prod.fst) = μ.prob A := by
  unfold Law.prob
  conv_rhs => rw [μ.expand]
  unfold Joint.law Law.ofMass
  dsimp only [Function.comp_apply]
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun y _ => by by_cases ha : A y <;> simp [ha,h.row]

omit [DecidableEq V] in
theorem Joint.second (h : Joint μ M) : (h.law.map Prod.snd).mass = col M := by
  funext x
  unfold Joint.law Law.ofMass Law.map Law.bind Law.point Law.mass Law.prob
  dsimp only
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_eq_single x]
  · simp
  · intro j _ hj; simp [hj]
  · simp

theorem Joint.error (h : Joint μ M) : h.law.E (fun i => lost i.1 i.2) = fail M := by
  unfold Joint.law Law.ofMass
  dsimp only
  rw [Fintype.sum_prod_type]
  rfl

theorem Plan.zero (h : Plan μ M) : fail M = 0 := by
  refine sum_eq_zero fun y _ => sum_eq_zero fun x _ => ?_
  by_cases hx : x ⊆ y
  · simp [lost,hx]
  · simp [h.sub y x hx]

end Sparse
