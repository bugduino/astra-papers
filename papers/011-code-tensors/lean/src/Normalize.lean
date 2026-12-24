import Models
import Transfer

/-! Equivalence with the unit-array formulation, including wordwise
phases. Scalar multiplication acts on the entire approximating sum. -/
noncomputable section
namespace Candidate
open Finset MvPolynomial
open scoped Classical
variable {R Q : Type} [Fintype R]

theorem Arithmetic.scale {s L : ℕ} {x : ArrayOn R Q} (h : Arithmetic s L x) (c : ℂ) :
    Arithmetic s L (c • x) := by
  obtain ⟨ι,fi,p,hl,hp,E⟩ := h
  refine ⟨ι,fi,fun i => c • p i,hl,fun i => scale_cost _ (hp i),?_⟩
  intro a
  simp only [Pi.smul_apply,smul_eq_mul,E,mul_sum,measured,coeff_smul]

variable [DecidableEq R]

theorem Partitions.scale {K : ℕ} {x : ArrayOn R Q} (h : Partitions K x) (c : ℂ) :
    Partitions K (c • x) := by
  obtain ⟨ι,fi,p,hl,hp,E⟩ := h
  refine ⟨ι,fi,fun i => c • p i,hl,?_,?_⟩
  · intro i
    obtain ⟨S,hS,l,r,he⟩ := hp i
    exact ⟨S,hS,c • l,r,fun a => by simp [he,mul_assoc]⟩
  · intro a
    simp [E,mul_sum]

def ScalarStable {U : Type} (D : Set (U → ℂ)) :=
  ∀ c : ℂ, Set.MapsTo (fun x => c • x) D D

omit [DecidableEq R] in
theorem arithmetic_stable (s L : ℕ) :
    ScalarStable (closure {x : ArrayOn R Q | Arithmetic s L x}) := by
  intro c
  apply Set.MapsTo.closure
  · exact fun _ h => Arithmetic.scale h c
  · exact continuous_const.smul continuous_id

theorem joined_stable (s L K : ℕ) :
    ScalarStable (closure (Joined (R := R) (Q := Q) s L (Partitions K))) := by
  intro c
  apply Set.MapsTo.closure
  · intro z hz
    obtain ⟨x,y,hx,hy,rfl⟩ := hz
    exact ⟨c • x,c • y,hx.scale c,hy.scale c,smul_add _ _ _⟩
  · exact continuous_const.smul continuous_id

section
variable {U : Type} [Fintype U]
def unitScale (x : U → ℂ) : ℂ := (Real.sqrt (mass x) : ℂ)⁻¹

theorem unitScale_pos (x : U → ℂ) (hx : 0 < mass x) : unitScale x ≠ 0 := by
  unfold unitScale
  exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hx).ne')

theorem unitScale_mass (x : U → ℂ) (hx : 0 < mass x) : mass (unitScale x • x) = 1 := by
  rw [mass_smul,unitScale,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (Real.sqrt_nonneg _),inv_pow,Real.sq_sqrt hx.le,inv_mul_cancel₀ hx.ne']

theorem overlap_scaled (x y : U → ℂ) (a b : ℂ) :
    overlap (a • x) (b • y) = (‖a‖ * ‖b‖) * overlap x y := by
  simp only [overlap,Pi.smul_apply,smul_eq_mul,norm_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem unscale {x y : U → ℂ} {a b : ℂ} {ε : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : overlap (a • x) (b • y) ^ 2 ≤ ε * mass (a • x) * mass (b • y)) :
    overlap x y ^ 2 ≤ ε * mass x * mass y := by
  rw [overlap_scaled,mul_pow,mass_smul,mass_smul] at h
  apply le_of_mul_le_mul_left _ (show 0 < (‖a‖ * ‖b‖)^2 by positivity)
  exact h.trans (le_of_eq (by ring))

/-- The magnitudes formulation avoids choosing phases on zero entries. -/
def UnitTest (D : Set (U → ℂ)) (v : U → ℂ) (ε : ℝ) :=
  ∀ (w x : U → ℂ), (∀ i, ‖w i‖ = ‖v i‖) → mass w = 1 → mass x = 1 → x ∈ D →
    overlap w x ^ 2 ≤ ε

theorem unit_iff {D : Set (U → ℂ)} (hd : ScalarStable D)
    {v : U → ℂ} (hv : 0 < mass v) (ε : ℝ) :
    UnitTest D (unitScale v • v) ε ↔
      ∀ x ∈ D, overlap v x ^ 2 ≤ ε * mass v * mass x := by
  constructor
  · intro H x hx
    rcases (mass_nn x).eq_or_lt with h|h
    · exact (overlap_sq _ _).trans (by rw [← h,mul_zero,mul_zero])
    have hm := unitScale_mass v hv
    have hn := unitScale_mass x h
    apply unscale (unitScale_pos v hv) (unitScale_pos x h)
    rw [hm,hn,mul_one,mul_one]
    exact H _ _ (fun _ => rfl) hm hn (hd _ hx)
  · intro H w x hw _ hn hx
    have he : overlap w x = overlap (unitScale v • v) x := by
      simp only [overlap,hw]
    have hm := unitScale_mass v hv
    rw [mass_smul] at hm
    rw [he,show overlap (unitScale v • v) x = ‖unitScale v‖ * overlap v x by
      simpa using overlap_scaled v x (unitScale v) 1,mul_pow]
    apply (mul_le_mul_of_nonneg_left (H x hx) (sq_nonneg ‖unitScale v‖)).trans
    rw [hn,mul_one,← mul_assoc,mul_comm _ ε,mul_assoc,hm,mul_one]
end

end Candidate
