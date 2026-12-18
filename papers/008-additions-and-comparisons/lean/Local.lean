import Diagonal
import Chirp
namespace Astra
noncomputable section
open Classical Finset Module Submodule Matrix MvPolynomial
variable {I J L T : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype T]
variable {m g ell k : ℕ}

def localChecks (A : L → J → I → ℤ) (y : V (J × (L × T))) : Set (V I) :=
  Set.range (localRow A y)

lemma rejected (A : L → J → I → ℤ) (ha : RankSum ℝ A k m)
    (hg : 0 < g) (y : V (J × (L × T)))
    (bad : ¬ Obstruction (localChecks A y) g ell k) :
    ∃ (p : Pattern I (2*g) (2*ell)) (x : V (Vars I (2*g) (2*ell) k)),
      finrank ℝ (LinearMap.ker ((system T A p k).map (eval x)).mulVecLin) ≤
        Fintype.card J * (Fintype.card L * Fintype.card T) - m * Fintype.card T ∧
      ((system T A p k).map (eval x)) *ᵥ y = 0 := by
  unfold Obstruction at bad
  push_neg at bad
  obtain ⟨rows,hlen,hs,U,hU,hker,hr⟩ := bad
  obtain ⟨w,hw⟩ := exists_linearIndependent_of_le_finrank hr
  let v := U.subtype ∘ w
  have hv : LinearIndependent ℝ v := hw.map' _ (ker_subtype U)
  obtain ⟨p,x,hx⟩ := parametrize (by omega : 0 < 2*g) rows hlen hs v
    (fun i => hU (w i).property)
  refine ⟨p,x,?_⟩
  rw [system_eval T A v p x hx]
  exact ⟨null_bound A v hv ha,annihilated A v y
    (fun i a => hker _ (w i).property _ ⟨a,rfl⟩)⟩

def gridVector {q : Type} {p : ℕ} (a : q → Fin p) : V q := fun i => (a i).val

lemma grid_inj {q : Type} {p : ℕ} : Function.Injective (gridVector (q:=q) (p:=p)) := by
  intro a b h
  ext i
  have hh : ((a i).val : ℝ) = (b i).val := congrFun h i
  exact_mod_cast hh

def failures (T : Type) [Fintype T] (A : L → J → I → ℤ) (g ell k p : ℕ) :
    Finset ((J × (L × T)) → Fin p) :=
  univ.filter (fun y => ¬ Obstruction (localChecks A (gridVector y)) g ell k)

theorem local_count (T : Type) [Fintype T] (A : L → J → I → ℤ) (ha : RankSum ℝ A k m)
    (hg : 0 < g) (ell p q : ℕ)
    (hq : q = Fintype.card J * (Fintype.card L * Fintype.card T)) :
    (failures T A g ell k p).card ≤
    ((2*g)^((2*ell)*Fintype.card I) * 2^q) *
      gridCost q p ^ ((k*(2*g) + Fintype.card I*(2*ell)) + (q - m*Fintype.card T)) := by
  let F := failures T A g ell k p
  let grid := (univ : Finset (Fin p)).image (fun i => (i.val : ℝ))
  have gsize : grid.card = p := by
    have inj : Function.Injective (fun i : Fin p => (i.val : ℝ)) := by
      intro i j h
      change (i.val : ℝ) = j.val at h
      exact Fin.ext (by exact_mod_cast h)
    unfold grid
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  let M := fun a : Pattern I (2*g) (2*ell) => system T A a k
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
  simpa only [F,Vars,Pattern,Fintype.card_coe,Fintype.card_fun,Fintype.card_sum,
    Fintype.card_prod,Fintype.card_fin,← pow_mul] using H

#print axioms local_count
end
end Astra
