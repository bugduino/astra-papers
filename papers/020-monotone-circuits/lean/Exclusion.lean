import Rectangle

/-! Bottom-up exception accounting shared by the two triangle simulations.
Processing a linear extension of the DAG allows earlier incomparable
nodes' exceptions to be removed as well. Each node is charged once. -/
noncomputable section
namespace Comparison
open Finset Frag
open scoped Classical
variable {X Y A J : Type} [Fintype X] [Fintype Y]
  {R : X → Y → A → Prop} {π : X → ℝ} {ν : Y → ℝ} {δ : ℝ}

def Avoids (P : Law X) (U : X → Prop) := Inside P (fun x => ¬ U x)

def Safe (R : X → Y → A → Prop) (P : Law X) (Q : Law Y) :=
  ∀ a, ¬ ∀ x y, 0 < P.wt x → 0 < Q.wt y → R x y a

/-- At each score pair the exceptional lines must work simultaneously
for all incoming states. The replacement state need only avoid the old
exceptions, and may use points outside the incoming half rectangle. -/
structure Preparation (R : X → Y → A → Prop) (π : X → ℝ) (ν : Y → ℝ)
    (δ : ℝ) (State : Law X → Law Y → Prop) : Prop where
  row_nn : ∀ x, 0 ≤ π x
  col_nn : ∀ y, 0 ≤ ν y
  safe : ∀ P Q, State P Q → Safe R P Q
  step : ∀ (U : X → Prop) (V : Y → Prop) (f : X → ℝ) (g : Y → ℝ),
    ∃ (E : X → Prop) (F : Y → Prop), mass π E ≤ δ ∧ mass ν F ≤ δ ∧
      ∀ P Q, State P Q → Avoids P U → Avoids Q V → Avoids P E → Avoids Q F →
        Half P Q f g →
        ∃ P' Q', State P' Q' ∧ Avoids P' U ∧ Avoids Q' V ∧ Box P' Q' f g

namespace Preparation
variable {State : Law X → Law Y → Prop} (prep : Preparation R π ν δ State)
include prep

theorem exclude (D : DAG X Y A J R) (S : Finset J)
    (down : ∀ i ∈ S, ∀ j, D.height j < D.height i → j ∈ S) :
    ∃ (U : X → Prop) (V : Y → Prop),
      mass π U ≤ S.card*δ ∧ mass ν V ≤ S.card*δ ∧
      ∀ i ∈ S, ∀ P Q, State P Q → Avoids P U → Avoids Q V →
        ¬ Half P Q (D.row i) (D.col i) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hn : S.Nonempty
    · obtain ⟨i,hi,hmax⟩ := S.exists_max_image D.height hn
      have sub (j) (hj : j ∈ S) (k) (hk : D.height k < D.height j) : k ∈ S.erase i := by
        refine mem_erase.mpr ⟨?_,down j hj k hk⟩
        rintro rfl
        exact not_lt.mpr (hmax _ hj) hk
      obtain ⟨U,V,hu,hv,prev⟩ := ih (S.erase i) (erase_ssubset hi)
        (fun j hj => sub j (mem_of_mem_erase hj))
      obtain ⟨E,F,he,hf,move⟩ := prep.step U V (D.row i) (D.col i)
      have cnt : (S.card:ℝ) = (S.erase i).card + (1:ℝ) := by
        exact_mod_cast (card_erase_add_one hi).symm
      refine ⟨fun x => U x ∨ E x,fun y => V y ∨ F y,?_,?_,?_⟩
      · rw [cnt,add_mul,one_mul]
        exact (mass_or prep.row_nn _ _).trans (add_le_add hu he)
      · rw [cnt,add_mul,one_mul]
        exact (mass_or prep.col_nn _ _).trans (add_le_add hv hf)
      intro j hj P Q hp hpu hqv half
      have hp' : Avoids P U := fun x hx h => hpu x hx (Or.inl h)
      have hq' : Avoids Q V := fun y hy h => hqv y hy (Or.inl h)
      by_cases hji : j = i
      · subst j
        obtain ⟨P',Q',h',hu',hv',box⟩ := move P Q hp hp' hq'
          (fun x hx h => hpu x hx (Or.inr h)) (fun y hy h => hqv y hy (Or.inr h)) half
        rcases D.step i with ⟨a,ha⟩ | ⟨u,v,lu,lv,hc⟩
        · exact prep.safe P' Q' h' a fun x y hx hy => ha x y (box x y hx hy)
        · exact (half_cover box hc).elim
            (prev u (sub _ hi _ lu) P' Q' h' hu' hv') (prev v (sub _ hi _ lv) P' Q' h' hu' hv')
      · exact prev _ (mem_erase.mpr ⟨hji,hj⟩) P Q hp hp' hq' half
    · rw [not_nonempty_iff_eq_empty.mp hn]
      exact ⟨fun _ => False,fun _ => False,by simp [mass],by simp [mass],by simp⟩

theorem no_dag [Fintype J] (D : DAG X Y A J R)
    (start : ∀ U V, mass π U ≤ Fintype.card J * δ → mass ν V ≤ Fintype.card J * δ →
      ∃ P Q, State P Q ∧ Avoids P U ∧ Avoids Q V) : False := by
  obtain ⟨U,V,hu,hv,h⟩ := prep.exclude D univ (fun _ _ _ _ => mem_univ _)
  obtain ⟨P,Q,hp,hpu,hqv⟩ := start U V hu hv
  apply h D.root (mem_univ _) P Q hp hpu hqv
  exact ⟨fun _ => True,fun _ => True,by rw [P.all]; norm_num,by rw [Q.all]; norm_num,
    fun x y _ _ _ _ => D.full x y⟩

end Preparation
end Comparison
