import Density

/-!
The sign transfer for an orbit sum. A strictly positive contribution
on a neighborhood is derived from one separated template and continuity.
The conclusion compares the actual integer counts, with ties preserved.
-/
namespace Study003.Graph
noncomputable section
open Classical Finset Study003.Orders
open Study003.Link (Test)
variable {U G : Type} [Fintype U] [Fintype G] [Nonempty G]

def direction (g : ℝ) : ℝ := if 0 < g then 1 else -1

def Agrees (g x : ℝ) : Prop := (x = 0 ↔ g = 0) ∧ (0 < x ↔ 0 < g)

/-- Pointwise hypotheses use the sum over actual vertex permutations. -/
structure Evidence (P : G → Equiv.Perm U) (t : Test) (rs : Rows U) (p q : U) (g : ℝ)
    (c : U → Fin 8) : Prop where
  separated : ∀ a, template c (P a p) ≠ template c (P a q)
  zero : g = 0 → ∀ m, 0 < m → ∀ y ∈ Orders.interior U m,
    orbit P (signal t rs p q) (coord y) = 0
  weak : ∀ m, 0 < m → ∀ y ∈ Orders.interior U m,
    0 ≤ direction g * orbit P (signal t rs p q) (coord y)
  strong : g ≠ 0 → 0 < direction g * orbit P (signal t rs p q) (template c)

omit [Fintype U] [Fintype G] [Nonempty G] in
theorem oriented {g x : ℝ} (h : g ≠ 0) (e : 0 < direction g * x) :
    Agrees g x ∧ direction g * x = |x| := by
  by_cases pos : 0 < g
  · simp [direction,pos] at e
    simp [Agrees,direction,pos,e,abs_of_pos e,e.ne',h]
  · simp [direction,pos] at e
    simp [Agrees,direction,pos,e.le,abs_of_neg e,e.ne,h]

variable {P : G → Equiv.Perm U} {t : Test} {rs : Rows U} {p q : U} {g : ℝ} {c : U → Fin 8}

theorem evidence_grid (ev : Evidence P t rs p q g c)
    (D d : ℕ) (hd : 0 < D) (dim : D = d + Fintype.card U) :
    ∃ m : ℕ, 0 < m ∧ D^2 * m^(D-1) < m.choose D ∧
      let S := interiorSum t (Rel rs) m p q
      Agrees g S ∧ (S = 0 ∨ ((D^2 * m^(D-1) : ℕ) : ℝ) < (m : ℝ)^d * |S|) := by
  have pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  by_cases hz : g = 0
  · let s := D^2 * (8*D)^(D-1)+1
    let m := 8*D*s
    have hm : 0 < m := Nat.mul_pos (Nat.mul_pos (by decide) hd) (Nat.succ_pos _)
    have h := orbit_endpoints P hm t rs p q
    rw [sum_eq_zero (ev.zero hz m hm)] at h
    have he := (mul_eq_zero.mp h.symm).resolve_left pos.ne'
    refine ⟨m,hm,scale_general hd (le_refl D) (Nat.lt_succ_self _),?_⟩
    simp [Agrees,he,hz]
  let f := fun x => (direction g * orbit P (signal t rs p q) x) / Fintype.card G
  have cont : ContinuousAt f (template c) :=
    (continuousAt_const.mul (orbit_cont P t rs p q ev.separated)).div_const _
  obtain ⟨m,hm,large,h⟩ := strict_sum c f cont
    (div_pos (ev.strong hz) pos) (fun m h y hy => div_nonneg (ev.weak m h y hy) pos.le)
    D d hd dim
  have e : ∑ y ∈ Orders.interior U m, f (coord y) =
      direction g * interiorSum t (Rel rs) m p q := by
    unfold f
    simp only [div_eq_mul_inv,← sum_mul,← mul_sum,orbit_endpoints P hm]
    rw [mul_left_comm,← div_eq_mul_inv,mul_div_cancel_left₀ _ pos.ne']
  rw [e] at h
  have mp : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have oriented' := oriented hz ((mul_pos_iff_of_pos_left (pow_pos mp d)).mp
    (lt_of_le_of_lt (Nat.cast_nonneg _) h))
  exact ⟨m,hm,large,oriented'.1,Or.inr (by rwa [← oriented'.2])⟩

def leafNumber (rs : Rows U) (p : U) :=
  Fintype.card (Ext (leaf (twoLevels (Rel rs)) (.inr p))
    (Fintype.card (Fin rs.length ⊕ U) + 1))

def probability (rs : Rows U) (p q : U) :=
  prob (twoLevels (Rel rs)) (.inr p) (.inr q)

/-- No lower bound on grid sums or integrals is assumed here. -/
theorem tests (covered : ∀ u, ∃ i, Rel rs i u)
    (ev : ∀ t, Evidence P t rs p q g c) :
    (leafNumber rs q = leafNumber rs p ↔ g = 0) ∧
    (leafNumber rs q > leafNumber rs p ↔ g > 0) ∧
    (probability rs p q = 1/2 ↔ g = 0) ∧
    (probability rs p q > 1/2 ↔ g > 0) := by
  let D := Fintype.card (Fin rs.length ⊕ U)
  have hD : D = rs.length + Fintype.card U := by
    dsimp only [D]
    rw [Fintype.card_sum,Fintype.card_fin]
  have ne : p ≠ q := by
    intro eq
    exact (ev .order).separated (Classical.choice (inferInstance : Nonempty G)) (by rw [eq])
  haveI : Nonempty U := ⟨p⟩
  have pos : 0 < D := Fintype.card_pos
  obtain ⟨m,hm,w,a,b⟩ := evidence_grid (ev .leaf) (D+1) (rs.length+1)
    (Nat.succ_pos _) (by omega)
  obtain ⟨l,hl,v,d,e⟩ := evidence_grid (ev .order) D rs.length pos hD
  have t₁ := leaf_sum_tests (Rel rs) covered hm p q w (by rwa [Fintype.card_fin])
  have t₂ := order_sum_tests (Rel rs) covered hl ne v (by rwa [Fintype.card_fin])
  exact ⟨t₁.1.trans a.1,t₁.2.trans a.2,t₂.1.trans d.1,t₂.2.trans d.2⟩

#print axioms tests

variable {I J : Type} [Fintype I] [Fintype J]

/-- It suffices to do the algebra on sorted pairs. Ties across
different pairs are allowed at the special template. -/
theorem evidence_of_sorted {rs : Rows (Upper I J)} {p q : Upper I J}
    {code : Upper I J → Fin 8}
    (sep : ∀ a : I → Bool, template code (flipPerm a p) ≠ template code (flipPerm a q))
    (base : ∀ z, Function.Injective z → (∀ u, 0 < z u ∧ z u < 1) → Ordered z →
      ∃ a : ℝ, 0 ≤ a ∧ orbit flipPerm (signal t rs p q) z = a*g)
    (strict : ∃ a : ℝ, 0 < a ∧ orbit flipPerm (signal t rs p q) (template code) = a*g) :
    Evidence flipPerm t rs p q g code := by
  have aux (m : ℕ) (y : Label (Upper I J) m) (hy : y ∈ Orders.interior (Upper I J) m) :=
    ordered_test (signal t rs p q) (fun x => ∃ a : ℝ, 0 ≤ a ∧ x = a*g) base y hy
  refine ⟨sep,?_,?_,?_⟩
  · intro hg m _ y hy
    obtain ⟨a,_,he⟩ := aux m y hy
    rw [he,hg,mul_zero]
  · intro m _ y hy
    obtain ⟨a,ha,he⟩ := aux m y hy
    rw [he,mul_left_comm]
    apply mul_nonneg ha
    unfold direction
    split
    · simpa only [one_mul] using (show 0 < g by assumption).le
    · simpa only [neg_mul,one_mul,neg_nonneg] using (not_lt.mp (show ¬ 0 < g by assumption))
  · intro h
    obtain ⟨a,ha,he⟩ := strict
    rw [he,mul_left_comm]
    apply mul_pos ha
    unfold direction
    split
    · simpa
    · simp only [neg_mul,one_mul,neg_pos]
      exact lt_of_le_of_ne (not_lt.mp (by assumption)) h

#print axioms evidence_of_sorted

end
end Study003.Graph
