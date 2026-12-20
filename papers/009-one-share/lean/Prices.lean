import Power
import Audit

/-! A statement directly in positive coordinates. The largest weight is
a single attained monomial, even if several monomials have that weight. -/
namespace Astra.Share
noncomputable section
open Classical Finset Real CNF Rate
variable {I : Type} [Fintype I] {F : Finset (V I)} {h f a : Fn I} {μ : ℝ}

def AtShare (F : Finset (V I)) (μ : ℝ) (X : V I) :=
  (∀ i, 0 < X i) ∧ ∃ w ∈ F, (∀ v ∈ F, weight v X ≤ weight w X) ∧
    partition F X = μ * weight w X

def Works (F : Finset (V I)) (μ : ℝ) (f : Fn I) :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ X, AtShare F μ X →
    partition F X / K ≤ f X ∧ f X ≤ K * partition F X

lemma share_iff (hb : Binary F) (hs : Supports F h) (x : V I) :
    AtShare F μ (zoom x) ↔ mass F h x = μ := by
  obtain ⟨le,w,hw,e⟩ := hs x
  have peak : weight w (zoom x) = exp (h x) := by rw [weight_exp hb hw,e]
  have ub (v) (hv : v ∈ F) : weight v (zoom x) ≤ weight w (zoom x) := by
    rw [peak,weight_exp hb hv,exp_le_exp]
    exact le v hv
  rw [mass,div_eq_iff (exp_pos _).ne',← peak]
  constructor
  · rintro ⟨_,v,hv,top,eq⟩
    rw [eq,le_antisymm (ub v hv) (top w hw)]
  · exact fun eq => ⟨fun _ => exp_pos _,w,hw,ub,eq⟩

theorem works_iff (hb : Binary F) (hs : Supports F h) :
    Works F μ f ↔ Fits F f (fun x => mass F h x = μ) := by
  constructor
  · rintro ⟨K,lo,ok⟩
    exact ⟨K,lo,fun x hx => ok _ ((share_iff hb hs x).mpr hx)⟩
  · rintro ⟨K,lo,ok⟩
    refine ⟨K,lo,fun X hx => ?_⟩
    have e : zoom (fun i => log (X i)) = X := funext fun i => exp_log (hx.1 i)
    have y := ok _ ((share_iff hb hs _).mp (e.symm ▸ hx : AtShare F μ (zoom (fun i => log (X i)))))
    rwa [e] at y

theorem price_test (hb : Binary F) (hs : Supports F h) (hμ : 1 < μ)
    {A} (p : Program I A) (ho : (f,a) ∈ A) :
    Works F μ f ↔ ∀ x, Rich F h μ x → a x = h x :=
  (works_iff hb hs).trans (criterion hb hs hμ p ho).1

/-- One exponentially small share, in actual prices. -/
theorem exponential (ε : ℝ) (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀,
      (∃ X, AtShare (flagged L) (2^(3*L)) X) ∧
      ∀ q B g, Positive _ q B → g ∈ B → Works (flagged L) (2^(3*L)) g →
        (5*((L/3:ℕ):ℝ)+1)^(alpha-ε) ≤ q := by
  obtain ⟨m₀,hm₀⟩ := dyadic ε hε
  refine ⟨3*m₀+12,fun L hL => ?_⟩
  let m := L / 3
  have hm : 4 ≤ m := by unfold m; omega
  obtain ⟨h,hs⟩ := optimum_exists (Study.flagged_inhabited L)
  have hu : L ≤ m^2 := by
    have := Nat.mul_le_mul_right m hm
    rw [sq]
    unfold m at *
    omega
  have th := hm₀ m (by unfold m; omega) L 2 (2*L+1) (by decide)
    (by unfold m; omega) hu (by unfold m; omega) (by omega) _ hs
  rw [show 5*L+1-(2*L+1) = 3*L by omega] at th
  obtain ⟨x,hx⟩ := th.1
  have hb := binary_flagged L
  exact ⟨⟨zoom x,(share_iff hb hs x).mpr hx⟩,
    fun q B g p ho ok => th.2 _ _ _ p ho ((works_iff hb hs).mp ok)⟩

end
end Astra.Share
