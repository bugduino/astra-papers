import TotalSparse
namespace Astra.Finite
noncomputable section
open Classical Finset Module Submodule Matrix MvPolynomial
variable {I J L T C : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype T] [Fintype C]
variable {z h k : ℕ}

def stacked (A : L → J → I → ℤ) (p : Pattern I z h) (k : ℕ) (l : L) :
    Matrix (Fin k) J (Poly (Params z h k)) := Matrix.of fun i j =>
      ∑ r : I, (A l j r : ℝ) • component p i r

def system (T : Type) (A : L → J → I → ℤ) (p : Pattern I z h) (k : ℕ) :
    Matrix (Fin k × (L × T)) (J × (L × T)) (Poly (Params z h k)) :=
  blockDiagonal (fun a => stacked A p k a.1)

lemma system_degree (A : L → J → I → ℤ) (p : Pattern I z h) (i : Fin k × (L × T))
    (j : J × (L × T)) : (system T A p k i j).totalDegree ≤ 2 := by
  rw [system,blockDiagonal_apply]
  split
  · simp only [stacked,Matrix.of_apply]
    exact totalDegree_finsetSum_le fun r _ =>
      (totalDegree_smul_le _ _).trans (component_deg _ _ _)
  · simp

lemma system_eval (T : Type) (A : L → J → I → ℤ) (v : Fin k → V I)
    (p : Pattern I z h) (x : V (Params z h k))
    (hx : ∀ i j, eval x (component p i j) = v i j) :
    (system T A p k).map (eval x) =
      blockDiagonal (fun a : L × T => viewed A v a.1) := by
  ext i j
  simp only [system,blockDiagonal_apply,map_apply]
  split
  · simp only [stacked,viewed,action,Matrix.of_apply,LinearMap.coe_mk,AddHom.coe_mk,
      smul_eq_C_mul,map_sum,map_mul,eval_C,hx]
  · exact map_zero _

variable {m : ℕ}
variable [Nonempty I]

lemma rejected (A : L → J → I → ℤ) (ha : RankSum ℝ A k m)
    (hg : 0 < z) (y : V (J × (L × T)))
    (bad : ¬ Limit (localChecks A y) z h k) :
    ∃ (p : Pattern I z h) (x : V (Params z h k)),
      finrank ℝ (LinearMap.ker ((system T A p k).map (eval x)).mulVecLin) ≤
        Fintype.card J * (Fintype.card L * Fintype.card T) - m * Fintype.card T ∧
      ((system T A p k).map (eval x)) *ᵥ y = 0 := by
  unfold Limit at bad
  push_neg at bad
  obtain ⟨rows,hs,U,hU,hker,hr⟩ := bad
  obtain ⟨w,hw⟩ := exists_linearIndependent_of_le_finrank hr
  let v := U.subtype ∘ w
  have hv : LinearIndependent ℝ v := hw.map' _ (ker_subtype U)
  obtain ⟨p,x,hx⟩ := parametrize (by omega : 0 < z) rows hs v
    (fun i => hU (w i).property)
  refine ⟨p,x,?_⟩
  rw [system_eval T A v p x hx]
  exact ⟨null_bound A v hv ha,annihilated A v y
    (fun i a => hker _ (w i).property _ ⟨a,rfl⟩)⟩

def failures (T : Type) [Fintype T] (A : L → J → I → ℤ) (z h k p : ℕ) :
    Finset ((J × (L × T)) → Fin p) :=
  univ.filter (fun y => ¬ Limit (localChecks A (gridVector y)) z h k)

theorem local_count (T : Type) [Fintype T] (A : L → J → I → ℤ) (ha : RankSum ℝ A k m)
    (hg : 0 < z) (h p q : ℕ)
    (hq : q = Fintype.card J * (Fintype.card L * Fintype.card T)) :
    (failures T A z h k p).card ≤
    ((Fintype.card I*z)^h * 2^q) *
      gridCost q p ^ ((k*z + h) + (q - m*Fintype.card T)) := by
  let F := failures T A z h k p
  let grid := (univ : Finset (Fin p)).image (fun i => (i.val : ℝ))
  have gsize : grid.card = p := by
    have inj : Function.Injective (fun i : Fin p => (i.val : ℝ)) := by
      intro i j h
      change (i.val : ℝ) = j.val at h
      exact Fin.ext (by exact_mod_cast h)
    unfold grid
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  let M := fun a : Pattern I z h => system T A a k
  let y := fun b : F => gridVector b.val
  have hi : Function.Injective y := grid_inj.comp Subtype.val_injective
  have hy : ∀ b : F, ∀ j, y b j ∈ grid := fun b j =>
    mem_image.mpr ⟨b.val j,mem_univ _,rfl⟩
  have H := bad_grid M (fun a i j => system_degree A a i j) grid y
    (Fintype.card J * (Fintype.card L * Fintype.card T) - m * Fintype.card T)
    hi hy (fun b => by
      have hb := b.property
      unfold F failures at hb
      exact rejected A ha hg (y b) (mem_filter.mp hb).2)
  rw [gsize] at H
  subst q
  simpa only [F,Params,Pattern,Fintype.card_coe,Fintype.card_fun,Fintype.card_sum,
    Fintype.card_prod,Fintype.card_fin,← pow_mul] using H


#print axioms local_count
end
end Astra.Finite
