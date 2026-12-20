import Trajectory
import BankView
namespace Astra.Finite
noncomputable section
open Classical Finset Module Submodule
variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    {R k h d z r u e : ℕ}

theorem combine_wide (p : L → J → I) (A : L → Set (V J)) {S : Set (V I)}
    (dist : Distance S h) (dense : Dense p e) (sp : Moment.Wide p R h) (hk : k ≤ R)
    (lim : ∀ i, Limit (A i) z r k)
    (gap : 64*(Fintype.card L * (k*(r+1)) + R*(e*u)) < Fintype.card L * R * (r+1)) :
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
      64*(Fintype.card L*(k*(r+1)) + R*(e*u)) := by
    calc
      _ ≤ (64*∑ i, f i)*(r+1) := Nat.mul_le_mul_right _ hi
      _ = 64*((∑ i, f i)*(r+1)) := Nat.mul_assoc _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ (all.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hc) _))
  exact (not_le_of_gt gap) top

variable {Q : Type} [Fintype Q] {t b a k l g w ell : ℕ}
theorem wide_good (G : Groups I Q) (c : ∀ i, (G i).card ≤ 16384)
    (peel : Peel G 160 100 h)
    (p : Routes I l t) (v : Fields l k t b a)
    (wide : t*(2*k)*(2*t^100)^4 < 2^w)
    (dense : Dense p e) (sp : Moment.Wide p R h) (hk : k ≤ R)
    (lim : ∀ i, Limit (checks (v i)) (2*g) u k)
    (gap : 64*(l * (k*(u+1)) + R*(e*(5*(Fintype.card I*(2*ell))))) < l * R * (u+1)) :
    let s := joined G c p v wide
    Apart (nullspace s.rows) h ∧ Robust (nullspace s.rows) g ell R h := by
  let s := joined G c p v wide
  have ker : ∀ x ∈ nullspace s.rows, solves G x := by
    intro x hx j
    rw [← group_form]
    exact hx (Sum.inl j)
  have hd : Distance (Set.range (groupRow G)) h := by
    let W := nullspace (groupRow G)
    have hv : ∀ x ∈ W, solves G x := by
      intro x hx j
      rw [← group_form]
      exact hx j
    intro x hx
    exact peel.apart (by decide) hv x (fun j => hx _ ⟨j,rfl⟩)
  have obstruction := combine_wide p (fun i => checks (v i)) hd dense sp hk lim
    (u:=5*(Fintype.card I*(2*ell))) (by simpa using gap)
  refine ⟨peel.apart (by decide) ker,robust_of_limit peel (by decide)
    (c:=5) (by decide) ker obstruction ?_⟩
  rintro x hx _ (⟨j,rfl⟩|⟨i,y,⟨⟨j,o⟩,rfl⟩,rfl⟩)
  · exact hx (Sum.inl j)
  · exact hx (Sum.inr (j,i,o))

#print axioms wide_good
end
end Astra.Finite
