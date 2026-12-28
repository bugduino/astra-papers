import Price

/-! Interpretation of the price floor as a bound for every decomposition
    of the restricted map, including the two restrictions of Lemma 2.2. -/
namespace ThreeSlices
noncomputable section
open Finset Module
open scoped Classical
variable {F V W U : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [AddCommGroup U] [Module F U]
variable {T : U →ₗ[F] V →ₗ[F] W} {X : Submodule F V} {Z : Submodule F W}
variable [FiniteDimensional F U] [FiniteDimensional F V] [FiniteDimensional F W]
  {a b c s : ℝ} {m n k : ℕ}

private theorem pull_dim (P : Submodule F (W ⧸ Z)) :
    finrank F (P.comap Z.mkQ) = finrank F Z + finrank F P := by
  let Q := P.comap Z.mkQ
  let g := Z.mkQ.comp Q.subtype
  have hr : LinearMap.range g = P := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact y.property
    · intro h
      obtain ⟨v,rfl⟩ := Z.mkQ_surjective x
      exact ⟨⟨v,h⟩,rfl⟩
  have he : (LinearMap.ker g).map Q.subtype = Z := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact (Submodule.Quotient.mk_eq_zero Z).mp (LinearMap.mem_ker.mp hy)
    · intro hx
      have hz : Z.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero Z).mpr hx
      have hq : x ∈ Q := show Z.mkQ x ∈ P from hz.symm ▸ P.zero_mem
      exact ⟨⟨x,hq⟩,LinearMap.mem_ker.mpr hz,rfl⟩
  have h := g.finrank_range_add_finrank_ker
  rw [hr] at h
  have he' := congrArg (fun N : Submodule F W => finrank F N) he
  dsimp only at he'
  rw [Submodule.finrank_map_subtype_eq] at he'
  rw [← he',add_comm]
  exact h.symm

theorem Floor.on_restriction (h : Floor T X Z a b c s) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (e : Slices (restricted T X Z) m n k) : s ≤ a*m + b*n + c*k := by
  obtain ⟨L,Y,P,hP,hL,hY,hk⟩ := e.subspaces
  have h1 : Y.map X.subtype ≤ X := by rintro _ ⟨y,_,rfl⟩; exact y.property
  have h2 : Z ≤ P.comap Z.mkQ := by
    intro w hw
    rw [Submodule.mem_comap,Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero Z).mpr hw]
    exact P.zero_mem
  have h3 : ∀ u ∈ L, (Y.map X.subtype).map (T u) ≤ P.comap Z.mkQ := by
    rintro u hu _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact hP u hu (Submodule.mem_map_of_mem hy)
  have he := h L _ _ h1 h2 h3
  have hh : (finrank F X:ℝ)-finrank F Y = finrank F (X ⧸ Y) := by
    exact sub_eq_of_eq_add (by exact_mod_cast Y.finrank_quotient_add_finrank.symm)
  rw [Submodule.finrank_map_subtype_eq,hh,pull_dim,Nat.cast_add,add_sub_cancel_left] at he
  apply he.trans
  gcongr

theorem lift_both (o : Optimal T a b c s) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (u : U) :
    (∀ i j l, Slices (restricted T (LinearMap.ker (T u)) ⊥) i j l →
      s/a - b*rk (T u)/a ≤ (a*i + b*j + c*l)/a) ∧
    (∀ i j l, Slices (restricted T ⊤ (LinearMap.range (T u))) i j l →
      s/a - c*rk (T u)/a ≤ (a*i + b*j + c*l)/a) := by
  have L := o.floor.left u
  have R := o.floor.right u
  rw [top_inf_eq,Submodule.comap_bot,hit_full] at L
  rw [bot_sup_eq,Submodule.map_top,hit_full] at R
  constructor
  · intro i j l e
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (L.on_restriction ha.le hb.le hc.le e) ha.le
  · intro i j l e
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (R.on_restriction ha.le hb.le hc.le e) ha.le
end
end ThreeSlices
