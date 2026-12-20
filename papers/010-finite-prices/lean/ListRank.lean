import ManyLists
namespace Astra.Finite
noncomputable section
open Classical Finset Module Submodule
variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    {R k h d z r u e : ℕ}

def Dense (p : L → J → I) (e : ℕ) :=
  ∀ c : I → ℕ, ∑ i, ∑ j, c (p i j) ≤ e * ∑ a, c a

def Cover (p : L → J → I) (R h : ℕ) :=
  ∀ U : Space I, Apart U h → R ≤ finrank ℝ U →
    ∃ W : Space I, W ≤ U ∧ finrank ℝ W = R ∧
      Fintype.card L * R ≤ 2*∑ i, finrank ℝ (W.map (readList (p i)))

theorem combine_limits (p : L → J → I) (A : L → Set (V J)) {S : Set (V I)}
    (dist : Distance S h) (dense : Dense p e) (sp : Cover p R h) (hk : k ≤ R)
    (lim : ∀ i, Limit (A i) z r k)
    (gap : 2*(Fintype.card L * (k*(r+1)) + R*(e*u)) < Fintype.card L * R * (r+1)) :
    Limit (checkSet S p A) z u R := by
  intro B cost U sub ker
  apply lt_of_not_ge
  intro big
  have far : Apart U h := fun x hx => dist x (fun a ha => ker _ hx a (Or.inl ha))
  obtain ⟨W,hw,eq,hi⟩ := sp U far big
  let f (i) := finrank ℝ (W.map (readList (p i)))
  have he (i) : f i * (r+1) ≤ k*(r+1) + R*density (cutRows B (p i)) := by
    refine rank_mass (lim i) ?_ ?_ (cut_span (hw.trans sub) (p i)) ?_
    · exact hk
    · exact (Submodule.finrank_map_le _ _).trans eq.le
    · rintro _ ⟨x,hx,rfl⟩ y hy
      change form (x ∘ p i) y = 0
      rw [← form_extend]
      exact ker _ (hw hx) _ (Or.inr ⟨i,y,hy,rfl⟩)
  have hc : ∑ i, density (cutRows B (p i)) ≤ e*u :=
    (dense (width B)).trans (Nat.mul_le_mul_left _ cost)
  have all := sum_le_sum (s:=univ) fun i _ => he i
  rw [← sum_mul,sum_add_distrib,sum_const,card_univ,smul_eq_mul,← mul_sum] at all
  have top : Fintype.card L * R * (r+1) ≤
      2*(Fintype.card L*(k*(r+1)) + R*(e*u)) := by
    calc
      _ ≤ (2*∑ i, f i)*(r+1) := Nat.mul_le_mul_right _ hi
      _ = 2*((∑ i, f i)*(r+1)) := Nat.mul_assoc _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ (all.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hc) _))
  exact (not_le_of_gt gap) top

end
end Astra.Finite
