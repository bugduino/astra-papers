import From539

/-! Derive the per-cut corollary of 539, including both orientations.
This is the small, constant-exponent allowance. Stage 532 has a
different allowance growing with the smaller side of the cut. -/
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {R Q : Type} [Fintype R] [DecidableEq R]

theorem PerCut.total {cap : Finset R → ℕ} {x : ArrayOn R Q} (hx : PerCut cap x)
    {K : ℕ} (size : ∑ S ∈ univ.filter Proper, cap S ≤ K) :
    Partitions K x := by
  obtain ⟨p,hp,E⟩ := hx
  let U := (univ : Finset (Finset R)).filter Proper
  let ι := Σ S : ↥U, Fin (cap S.val)
  refine ⟨ι,inferInstance,fun z => p z.1.val z.2,?_,?_,?_⟩
  · unfold ι
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [← sum_attach U] at size
    exact size
  · intro z
    exact ⟨z.1.val,(mem_filter.mp z.1.property).2,hp _ _⟩
  · intro a
    rw [E, Fintype.sum_sigma,← sum_attach U]
    rfl

theorem small_cut_total (k : ℕ) {K : ℕ} (size : 2^Fintype.card R*k ≤ K)
    {x : ArrayOn R Q} (hx : PerCut (fun _ => k) x) :
    Partitions K x := by
  apply hx.total
  rw [sum_const,smul_eq_mul]
  have H := card_filter_le (univ : Finset (Finset R)) Proper
  rw [card_univ,Fintype.card_finset] at H
  exact (Nat.mul_le_mul_right k H).trans size

variable [Fintype Q] [DecidableEq Q] {r : ℕ}
theorem small_cuts (C : HalfCode R Q r) (I : Finset R)
    {s L K k : ℕ} {ε : ℝ} (h : ProjectedComparison C I s L K ε)
    (size : 2^Fintype.card ↥Iᶜ*k ≤ K) (u : I → Q → ℂ) (y : ArrayOn ↥Iᶜ Q)
    (hy : y ∈ closure (Joined s L (PerCut (fun _ => k)))) :
    overlap (C.contract I (pure u)) y ^ 2 ≤
      ε * mass (C.contract I (pure u)) * mass y := by
  apply h
  apply closure_mono _ hy
  intro z hz
  obtain ⟨a,b,ha,hb,rfl⟩ := hz
  exact ⟨a,b,ha,small_cut_total k size hb,rfl⟩

theorem cheap_all_cuts {c : ℝ} (hc : 0 < c) :
    ∃ H : ℕ, ∀ h : ℕ, H ≤ h →
    let q := ((2^(2*h) : ℕ) : ℝ)
    2^(2*h.sqrt) * ⌊q^(c/2)⌋₊ ≤ ⌊q^c⌋₊ := by
  obtain ⟨H,hs⟩ := split_budget (half_pos hc)
  refine ⟨H,?_⟩
  intro h hh q
  have E : 2^(2*h.sqrt) ≤ ⌊q^(c/2)⌋₊ := hs h hh
  have hq : 0 < q := by unfold q; positivity
  apply Nat.le_floor
  rw [Nat.cast_mul]
  have hk : (↑⌊q^(c/2)⌋₊ : ℝ) ≤ q^(c/2) := Nat.floor_le (by positivity)
  have he := mul_le_mul ((Nat.cast_le.mpr E).trans hk) hk (Nat.cast_nonneg _) (by positivity)
  rwa [← Real.rpow_add hq,add_halves] at he

end Candidate
