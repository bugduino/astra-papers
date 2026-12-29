import Rate021

/-! The projection need only accept bases and reject the indicated hyperplanes.
Even an outer relaxation with strictly positive cost outside each such hyperplane
obeys the same inequality bound. -/
namespace Applications021
noncomputable section
open Finset Binary021
open scoped Classical
variable {E B J K Z : Type} [Fintype E] [Fintype B] [Fintype J] [Fintype K] [Fintype Z]
variable {k q : ℕ}

theorem spanning_mono {s t : Finset (Ground E B)} (h : s ⊆ t) (hs : containsBasis s) :
    containsBasis t := by
  obtain ⟨u,hu,hu'⟩ := hs
  exact ⟨u,hu,Subset.trans hu' h⟩

private lemma unitRange (s : Finset (Ground E B)) (v : Ground E B) :
    inc s v ∈ Set.Icc (0:ℝ) 1 := by
  unfold inc
  split <;> simp

theorem Results.promise (r : Results E B k q) (lp : LP (Ground E B) J K Z)
    (hu : ∀ x : Bases E B, ∃ u ∈ projection lp, u ≤ inc x.val)
    (hv : ∀ y : Nonzero E B, ¬ ∃ u ∈ projection lp, u ≤ inc (orthogonal y)) :
    threshold k q < Fintype.card J + 3 * Fintype.card (Ground E B) := by
  rw [← factor_count]
  apply r.reserved
  let U := fun x : Bases E B => inc x.val
  let V := fun y : Nonzero E B => inc (orthogonal y)
  have yes (x : Bases E B) : ∃ z : Z → ℝ, (∀ j, ∑ i, lp.A j i * z i ≤ lp.b j) ∧
      (∀ k, ∑ i, lp.B k i * z i = lp.r k) ∧
      ∀ v, lp.c v + ∑ i, lp.P v i * z i ≤ U x v := by
    obtain ⟨_, ⟨z,ha,hb,hp⟩,hle⟩ := hu x
    exact ⟨z, ha, hb, fun v => (hp v).le.trans (hle v)⟩
  have no (y : Nonzero E B) : ¬ ∃ z : Z → ℝ, (∀ j, ∑ i, lp.A j i * z i ≤ lp.b j) ∧
      (∀ k, ∑ i, lp.B k i * z i = lp.r k) ∧
      ∀ v, lp.c v + ∑ i, lp.P v i * z i ≤ V y v := by
    rintro ⟨z,ha,hb,hp⟩
    exact hv y ⟨fun v => lp.c v + ∑ i, lp.P v i * z i, ⟨z,ha,hb,fun _ => rfl⟩,hp⟩
  obtain ⟨ε,a,d,he,ha,hd,H⟩ := Lift021.factor_free lp.A lp.b lp.B lp.r lp.P lp.c U V
    (fun _ _ => unitRange _ _) (fun _ _ => unitRange _ _) yes no
  refine ⟨fun _ => 1, ε,a,d,fun _ => one_pos,he,ha,hd,?_⟩
  intro x y
  rw [one_mul]
  exact (table_eq x y).trans (H x y)

theorem Results.outer (r : Results E B k q) (lp : LP (Ground E B) J K Z)
    (hp : basePoly E B ⊆ projection lp)
    (hcost : ∀ (y : Nonzero E B) (u : Ground E B → ℝ), u ∈ projection lp →
      0 < ∑ v ∈ univ \ orthogonal y, u v) :
    threshold k q < Fintype.card J + 3 * Fintype.card (Ground E B) := by
  apply r.promise lp
  · intro x
    exact ⟨inc x.val,hp (subset_convexHull ℝ _ ⟨x.val,x.property,rfl⟩), le_rfl⟩
  · rintro y ⟨u, h, hle⟩
    apply (not_lt_of_ge _ (hcost y u h))
    apply sum_nonpos
    intro v hv
    simpa [inc,(mem_sdiff.mp hv).2] using hle v

end
end Applications021
